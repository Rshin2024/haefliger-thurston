"""Verify the orientation comparison against fresh primary project objects.

Run from this directory with Python 3.9 or newer. This script makes no
network requests. The build directory is temporary unless --objects is given.
"""
import argparse
from contextlib import contextmanager
from concurrent.futures import ThreadPoolExecutor, FIRST_COMPLETED, wait
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
REV = "274ed6d67d9b226c557813b9ce437574cccdce11"
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
SOURCE = re.compile(r"^(?:public )?import (\w+)", re.M)
AXIOMS = re.compile(r"'(.+?)' depends on axioms:\s*\[([^\]]*)\]")
BAD = re.compile(r"\b(sorry|admit|unsafe|axiom|implemented_by|native_decide)\b")

@contextmanager
def build_area(path):
    if path is None:
        with tempfile.TemporaryDirectory(prefix="ht-lean-") as folder:
            yield Path(folder)
    else:
        folder = path.resolve()
        folder.mkdir(parents=True, exist_ok=False)
        yield folder

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mathlib", required=True, type=Path)
    parser.add_argument("--primary", required=True, type=Path,
                        help="previously built object directory from the main verifier")
    parser.add_argument("--lean", default="lean")
    parser.add_argument("--workers", type=int, default=2)
    parser.add_argument("--fresh", nargs="?", default=None, const="PlusGermFinal", choices=sorted(f.stem for f in ROOT.glob("*.lean")),
                        help="replay the named module and all of its imports using leanchecker --fresh")
    parser.add_argument("--objects", type=Path,
                        help="retain build products for the optional proof audit in this new directory")
    args = parser.parse_args()
    if args.workers < 1:
        parser.error("Use at least one worker.")
    mathlib = args.mathlib.resolve()
    version = subprocess.check_output([args.lean, "--version"], text=True).strip()
    print(version, flush=True)
    if "version 4.34.0-rc1," not in version or "3447a668783dbce1a8fdb97101dd067687b2b418" not in version:
        sys.exit("Wrong Lean toolchain. See lean-toolchain.")
    commit = subprocess.check_output(["git", "-C", str(mathlib), "rev-parse", "HEAD"], text=True).strip()
    if commit != REV:
        sys.exit("Mathlib does not match " + REV)
    print("mathlib", commit, flush=True)
    changes = subprocess.check_output(["git", "-C", str(mathlib), "status", "--porcelain",
                                       "--untracked-files=no"], text=True)
    if changes.strip():
        sys.exit("Please use an unmodified copy of the pinned mathlib revision.")
    primary=args.primary.resolve()
    records=list(ROOT.parent.glob('*.lean'))
    required={p.stem for p in records}
    if 'HTSmooth' not in required or {p.stem for p in primary.glob('*.olean')}!=required:
        sys.exit('Use the dedicated primary --objects directory from the same release.')
    for f in records:
        if f.stat().st_mtime_ns > (primary/(f.stem+'.olean')).stat().st_mtime_ns:
            sys.exit('Source newer than primary object '+f.name)
    if any(f.stem in required for f in ROOT.glob('*.lean')):
        sys.exit('An application would shadow a primary module.')
    paths = [primary,mathlib/".lake/build/lib/lean"]
    paths.extend(sorted((mathlib/".lake/packages").glob("*/.lake/build/lib/lean")))
    if mathlib.parent.name == "packages":
        paths.extend(sorted(p for p in mathlib.parent.glob("*/.lake/build/lib/lean") if p not in paths))
    files = {f.stem: f.read_text() for f in ROOT.glob("*.lean")}
    deps = {name: set(SOURCE.findall(s)) & files.keys() for name,s in files.items()}
    for name,s in files.items():
        # Word scan only; the Lean kernel's dependency reports are checked below.
        for match in BAD.finditer(re.sub(r"/-.*?-/", "", re.sub(r"--[^\n]*", "", s), flags=re.S)):
            sys.exit("Unexpected declaration or tactic in " + name + " " + match[0])
    expected = sum(len(re.findall(r"^#print axioms ", s, re.M)) for s in files.values())
    if len(files) != 20 or expected != 10:
        sys.exit("Unexpected source or query count.")
    used = set()
    todo = ["PlusGermFinal"]
    while todo:
        k = todo.pop()
        if k not in used:
            used.add(k)
            todo.extend(deps[k])
    if used != files.keys():
        sys.exit("Unexpected files beyond the import closure.")
    done = set()
    output = {}
    with build_area(args.objects) as temp, ThreadPoolExecutor(args.workers) as pool:
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(temp),*map(str,paths)]))
        env.setdefault("LEAN_NUM_THREADS", "2")
        def build(name):
            proc = subprocess.run([args.lean, "-DwarningAsError=true", "-o",
                       str(Path(temp)/(name+".olean")), name+".lean"],
                       text=True, cwd=ROOT, capture_output=True, env=env)
            if proc.returncode != 0:
                raise RuntimeError(proc.stdout + proc.stderr)
            return proc.stdout + proc.stderr
        todo, jobs = set(files), {}
        # Choose prerequisites of many future modules first.
        priority = {n: sum(n in d for d in deps.values()) for n in files}
        while todo or jobs:
            batch = sorted((n for n in todo if deps[n] <= done),
                           key=lambda n: (-priority[n], n))
            for n in batch[:args.workers-len(jobs)]:
                print("Checking", n, flush=True)
                todo.remove(n)
                jobs[pool.submit(build, n)] = n
            if not jobs:
                sys.exit("Cyclic local dependency.")
            for job in wait(jobs, return_when=FIRST_COMPLETED).done:
                name = jobs.pop(job)
                output[name] = job.result()
                queries = re.findall(r"^#print axioms (\S+)", files[name], re.M)
                results = [t for t, _ in AXIOMS.findall(output[name])]
                results.extend(re.findall(r"'(.+?)' does not depend on any axioms", output[name]))
                if len(queries) != len(results):
                    raise RuntimeError(name + " produced " + str(len(results)) + " reports for " +
                                       str(len(queries)) + " queries\n" + output[name])
                done.add(name)
        if args.fresh:
            # Resolve the actual binary rather than the elan wrapper and
            # ensure that findSysroot points at exactly the chosen toolchain.
            sysroot = Path(subprocess.check_output([args.lean, "--print-prefix"], text=True).strip())
            env["PATH"] = str(sysroot/"bin") + os.pathsep + env["PATH"]
            env["LEAN_SYSROOT"] = str(sysroot)
            env["LEAN_NUM_THREADS"] = str(min(2, args.workers))
            print("Starting a fresh kernel replay for", args.fresh, flush=True)
            subprocess.run([str(sysroot/"bin/leanchecker"), "--fresh", "-v", args.fresh],
                           cwd=temp,env=env,check=True)
            print("Fresh replay passed", flush=True)
    for nm in ("PlusGermFinal",):
        if nm not in output: continue
        print("Target and definitions", nm)
        for line in output[nm].splitlines():
            if not AXIOMS.search(line) and "does not depend on any axioms" not in line:
                print(line)
    found = []
    for name in sorted(output):
        for theorem,axioms in AXIOMS.findall(output[name]):
            deps = {v.strip() for v in axioms.split(",") if v.strip()}
            if deps - STANDARD:
                sys.exit("Unexpected axiom in " + theorem + " " + str(deps))
            found.append(theorem)
            print(theorem, "uses", ", ".join(sorted(deps)))
        for theorem in re.findall(r"'(.+?)' does not depend on any axioms",output[name]):
            found.append(theorem)
            print(theorem,"uses no axioms")
    if len(found) != expected or not expected:
        sys.exit("Incomplete audit; found %d checks but expected %d" % (len(found),expected))
    if len(set(found)) != 10:
        sys.exit("Unexpected number of distinct names.")
    print("PASS (%d modules, %d queried theorems, %d distinct names)" %
          (len(files), len(found), len(set(found))))

if __name__ == "__main__":
    main()

