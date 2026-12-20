"""Check Ortho.Main from source on top of prebuilt t1 and Mathlib objects."""
import argparse
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
FINITE = ROOT.parent.parent
IMPORT = re.compile(r"^import ([\w.]+)", re.M)
QUERY = re.compile(r"^#print axioms ([\w.]+)$", re.M)
OUTPUT = re.compile(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]")
STANDARD = {"propext", "Classical.choice", "Quot.sound"}


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def module(name, suffix):
    return Path(*name.split(".")).with_suffix(suffix)


def require(test, message):
    if not test:
        raise RuntimeError(message)


def check_inputs(t1, lib, objects):
    spec = json.loads((ROOT / "manifest.json").read_text())
    require(sha(t1 / "sources.json") == spec["t1_sources_sha256"], "Wrong t1 source inventory")
    require((t1 / "lean-toolchain").read_text().strip() == spec["lean"], "Wrong t1 toolchain")
    direct = spec["t1_direct"]
    for name, checksum in direct.items():
        require(sha(t1 / module(name, ".lean")) == checksum, "Wrong t1 input " + name)
        require(any((d / module(name, ".olean")).is_file() for d in objects),
                "Missing prebuilt t1 object " + name)
    for name, checksum in spec["mathlib_direct"].items():
        require(sha(lib / module(name, ".lean")) == checksum, "Wrong Mathlib input " + name)
    modules = spec["modules"]
    require(set(modules) == {"Ortho." + p.stem for p in (ROOT / "Ortho").glob("*.lean")},
            "Supplement source inventory mismatch")
    deps, queries = {}, {}
    for name, meta in modules.items():
        path = ROOT / module(name, ".lean")
        require(sha(path) == meta["sha256"], "Digest mismatch for " + name)
        text = path.read_text()
        inputs = IMPORT.findall(text)
        require(inputs == meta["imports"], "Import mismatch for " + name)
        require(set(inputs) <= set(modules) | set(direct) | set(spec["mathlib_direct"]),
                "Unlisted dependency of " + name)
        deps[name] = set(inputs) & set(modules)
        queries[name] = ["RegularityProfile.Ortho." + q for q in QUERY.findall(text)]
    seen, stack = set(), ["Ortho.Main"]
    while stack:
        name = stack.pop()
        if name not in seen:
            seen.add(name)
            stack.extend(deps[name])
    require(seen == set(modules), "Module outside the Ortho.Main import closure")
    print("t1 sources.json", spec["t1_sources_sha256"])
    print("Mathlib pin", spec["mathlib"])
    print("Digests checked for", len(direct), "direct t1 imports,",
          len(spec["mathlib_direct"]), "direct Mathlib imports and", len(modules), "local modules.")
    return deps, queries


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    mode = ap.add_mutually_exclusive_group(required=True)
    mode.add_argument("--workspace", action="store_true", help="Use the original workspace object paths")
    mode.add_argument("--objects", type=Path, help="Read-only t1 object root containing Result/Exact.olean")
    ap.add_argument("--t1", type=Path, help="Read-only t1 source directory")
    ap.add_argument("--mathlib", type=Path, help="Pinned Mathlib source with compiled dependency cache")
    ap.add_argument("--lean", help="Lean 4.34.0-rc1 executable")
    ap.add_argument("--guard", type=Path, help="Optional Python compiler queue wrapper")
    ap.add_argument("--jobs", type=int, default=1, choices=(1, 2))
    ap.add_argument("--fresh", action="store_true", help="Also run leanchecker --fresh on Ortho.Main")
    args = ap.parse_args()
    t1 = (args.t1 or FINITE / "checks/t1").resolve()
    local_guard = FINITE / "lean-finite-guard.py"
    guard = args.guard or (local_guard if local_guard.exists() else None)
    default_lean = Path.home() / ".elan/toolchains/leanprover--lean4---v4.34.0-rc1/bin/lean"
    lean = args.lean or (str(default_lean) if default_lean.is_file() else "lean")
    if args.workspace:
        require(guard is not None, "Workspace builds require the shared compiler queue")
        objects = [FINITE / p for p in ("formal/complete", "checks/warm3", "checks/warm2",
                   "checks/warm1", "checks/warm0", "checks/augbuild", "checks/uniform0")]
        default_lib = FINITE.parent / "research/upstream/mathlib4"
    else:
        objects = [args.objects.resolve()]
        default_lib = t1 / ".lake/packages/mathlib"
    lib = (args.mathlib or default_lib).resolve()
    prefix = [sys.executable, "-B", str(guard.resolve())] if guard else []
    version = subprocess.check_output(prefix + [lean, "--version"], cwd=ROOT, text=True).strip()
    require("version 4.34.0-rc1," in version, "Wrong Lean version: " + version)
    print(version)
    print("t1 objects", "workspace overlay" if args.workspace else "single input directory")
    deps, expected = check_inputs(t1, lib, objects)
    paths = [*objects, lib / ".lake/build/lib/lean"]
    paths.extend(sorted((lib / ".lake/packages").glob("*/.lake/build/lib/lean")))
    if lib.parent.name == "packages":
        paths.extend(sorted(p for p in lib.parent.glob("*/.lake/build/lib/lean") if p not in paths))
    print("Fresh local build with warnings as errors using", args.jobs, "worker(s).", flush=True)
    with tempfile.TemporaryDirectory(prefix="replay-", dir=ROOT) as folder:
        output = Path(folder)
        (output / "Ortho").mkdir()
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([folder, *map(str, paths)]),
                   LEAN_NUM_THREADS="1")
        def build(name):
            cmd = prefix + [lean, "-DwarningAsError=true", "-o",
                str(output / module(name, ".olean")), str(module(name, ".lean"))]
            proc = subprocess.run(cmd, cwd=ROOT, env=env, text=True,
                stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            require(proc.returncode == 0, name + "\n" + proc.stdout)
            found = OUTPUT.findall(proc.stdout)
            require([s for s, _ in found] == expected[name], "Incomplete axiom audit: " + name)
            for thm, used in found:
                axioms = {s.strip() for s in used.split(",") if s.strip()}
                require(axioms <= STANDARD, "Unexpected dependency in " + thm + ": " + str(axioms))
            return proc.stdout
        pending, running, done = set(deps), {}, {}
        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            while pending or running:
                available = sorted(n for n in pending if deps[n] <= done.keys())
                for name in available[:args.jobs - len(running)]:
                    pending.remove(name)
                    running[pool.submit(build, name)] = name
                require(running, "Dependency cycle")
                finished, _ = wait(running, return_when=FIRST_COMPLETED)
                for job in finished:
                    name = running.pop(job)
                    done[name] = job.result()
                    print("OK", name, flush=True)
        for name in sorted(done):
            if done[name].strip():
                print(done[name].rstrip())
        if args.fresh:
            root = Path(subprocess.check_output(prefix + [lean, "--print-prefix"],
                                                cwd=ROOT, env=env, text=True).strip())
            env["PATH"] = str(root / "bin") + os.pathsep + env["PATH"]
            env["LEAN_SYSROOT"] = str(root)
            print("Fresh kernel check of Ortho.Main", flush=True)
            subprocess.run(prefix + [str(root / "bin/leanchecker"), "--fresh", "-v", "Ortho.Main"],
                           env=env, cwd=output, check=True)
            print("Fresh kernel check passed.")
    queries = [name for row in expected.values() for name in row]
    require(len(queries) > 0, "No axiom queries")
    print("PASS", len(done), "local modules,", len(queries), "axiom checks,",
          len(set(queries)), "distinct declarations.")


if __name__ == "__main__":
    main()
