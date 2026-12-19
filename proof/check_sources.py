"""Check the published sources, exact import closure and recorded build summary.

This is an integrity check only. Run verify.py to check the mathematical
proofs and the separate direct audit to reconstruct their dependencies.
"""
import argparse
import hashlib
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
FILES = 2986
REPORTS = 27
PIN = "47186a975d1bbc02576a94bc504eab83513b15cf03159b29e20d1d50fbb0a268"
REQUIRED = frozenset({
    "DirectQuestion.answer",
    "DirectQuestion.extend",
    "DirectQuestion.four",
    "HaefligerThurston.Direct.four",
    "HaefligerThurston.Fourier.Tower.Seed.arrays",
    "HaefligerThurston.Fourier.Tower.Seed.complete",
    "HaefligerThurston.Geometric.Above.Thick.transport",
    "HaefligerThurston.Geometric.Front.contract",
    "HaefligerThurston.Geometric.Front.initial",
    "HaefligerThurston.Geometric.Front.thick_family",
    "HaefligerThurston.Geometric.Front.through_lower",
    "HaefligerThurston.all_frames",
    "HaefligerThurston.direct_above_one",
    "HaefligerThurston.direct_four",
    "HaefligerThurston.smooth",
    "HaefligerThurston.step_direct",
    "PlainHaefliger.any_point",
    "PlainHaefliger.fiber_basepoint",
    "PlainHaefliger.normal_continuous",
    "PlainHaefliger.question_iff",
    "PlainHaefliger.round_extension",
    "PlainHaefliger.solution",
    "PlainHaefliger.sphere_four",
    "SmoothTransport.Box.Window.acyclic",
    "SmoothTransport.Box.cube",
    "SmoothTransport.Box.free",
    "SmoothTransport.Box.last",
})
STANDARD = {"Classical.choice","Quot.sound","propext"}

def require(ok, msg):
    if not ok:
        sys.exit("Check failed. " + msg)

def sources():
    decls = {}
    checks = 0
    tree = hashlib.sha256()
    external = set()
    for f in sorted(HERE.glob("*.lean"),key=lambda p:p.stem):
        require(f.is_file() and not f.is_symlink(),f"Unexpected source {f.name}")
        raw = f.read_bytes()
        tree.update(f.name.encode("utf-8") + b"\0" + hashlib.sha256(raw).digest())
        text = raw.decode("utf-8")
        deps = set(re.findall(r"^(?:public )?import ([\w.]+)",text,re.M))
        decls[f.stem] = {d for d in deps if not d.startswith("Mathlib.")}
        external.update(deps - decls[f.stem])
        checks += len(re.findall(r"^#print axioms \S+",text,re.M))
    require(len(decls)==FILES and checks==REPORTS,"Incomplete or unexpected source set")
    require(tree.hexdigest()==PIN, "Unexpected source bytes")
    require(len({m.casefold() for m in decls})==FILES, "Case-insensitive duplicate names")
    cache = (HERE/"mathlib-modules.txt").read_text().splitlines()
    require(sorted(external)==cache,"Unexpected list of mathlib cache targets")
    used = set()
    todo = ["HTSmooth"]
    while todo:
        m = todo.pop()
        require(m in decls, "Unknown local import " + m)
        if m not in used:
            used.add(m)
            todo.extend(decls[m])
    require(used==decls.keys(), "Local sources outside the main import closure")
    print("Verified",FILES,"Lean source files in the closure of HTSmooth and",checks,"axiom requests.")
    print("Source digest",PIN)

def recorded(summary):
    s = summary.read_text(encoding="utf-8").splitlines()
    version, commit, mathlib = ('4.34.0-rc1', '3447a668783dbce1a8fdb97101dd067687b2b418', '274ed6d67d9b226c557813b9ce437574cccdce11')
    require(len(s) > FILES + REPORTS + 4, "Truncated build log")
    require("version " + version + "," in s[0] and commit in s[0] and
            s[1] == "mathlib " + mathlib, "Unexpected compiler or library")
    start = "Starting a fresh kernel replay for HTSmooth"
    end = "Fresh replay passed"
    require(s.count(start) == 1 and s.count(end) == 1 and
            s.index(start) == FILES + 2 and s.index(end) > s.index(start),
            "No complete HTSmooth replay in log")
    require([i for i,x in enumerate(s) if x.startswith("Starting a fresh kernel replay")] ==
            [s.index(start)], "Multiple replay starts")
    require(sorted(x for x in s if x.startswith("Checking ")) ==
            sorted("Checking " + f.stem for f in HERE.glob("*.lean")) and
            all(x.startswith("Checking ") for x in s[2:FILES+2]),
            "Module names or multiplicities differ from the source inventory")
    require(s[-1] == f"PASS ({FILES} modules, {REPORTS} queried theorems, {REPORTS} distinct names)"
            and len([x for x in s if x.startswith("PASS (")]) == 1,
            "Build summary does not match the expected module or query count")
    names = []
    for i,line in enumerate(s):
        row = re.fullmatch(r"([^ \t]+) uses (.+)",line)
        if not row:
            continue
        require(i > s.index(end), "Unexpected location for an axiom report")
        names.append(row[1])
        require(row[2] == ", ".join(sorted(STANDARD)), "Unexpected axiom list in " + row[1])
    require(sorted(names)==sorted(REQUIRED) and len(names)==REPORTS,
            "Missing or repeated names in axiom reports")
    print("Recorded log contains the exact module and query lists and a fresh HTSmooth replay.")

if __name__ == "__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sources-only",action="store_true",help="Skip reading the build summary")
    parser.add_argument("--log",type=Path,default=HERE/"audit.txt")
    args=parser.parse_args()
    sources()
    if not args.sources_only:
        recorded(args.log)
    print("Integrity check only. Use verify.py for a new proof check.")
