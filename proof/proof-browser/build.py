"""Build one portable Proof-guide.html for the HT01 source and a direct-audit report.

This reads existing compiler objects. It performs no dependency or kernel replay.
Run with --help to see the paths. The output must be a new file.
"""
import argparse
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", "--root", dest="source", type=Path, default=HERE.parent,
                        help="Directory with all 2986 flat Lean sources (default: browser parent)")
    parser.add_argument("--audit", type=Path,
                        help="One direct-audit report (default: SOURCE/direct-audit/verified)")
    for arg in ["objects", "mathlib", "sysroot", "out"]:
        parser.add_argument("--" + arg, type=Path, required=True)
    parser.add_argument("--preview", action="store_true",
                        help="Use preflight tables only and mark the result as a preview")
    parser.add_argument("--require-matching-objects", action="store_true",
                        help="Reject a range extraction from a different build of the same source")
    args = parser.parse_args()
    if args.out.exists() or args.out.is_symlink():
        parser.error("Supply a new output path")
    src = args.source.resolve()
    obj = args.objects.resolve()
    tool = args.sysroot.resolve()
    ml = args.mathlib.resolve()
    report = (args.audit or src / "direct-audit/verified").resolve()
    if not (src / "HTSmooth.lean").is_file() or not (obj / "HTSmooth.olean").is_file():
        parser.error("Need HTSmooth.lean in --source and HTSmooth.olean in --objects")
    paths = [obj, ml / ".lake/build/lib/lean"]
    paths.extend(sorted((ml / ".lake/packages").glob("*/.lake/build/lib/lean")))
    if ml.parent.name == "packages":
        paths.extend(sorted(d for d in ml.parent.glob("*/.lake/build/lib/lean") if d not in paths))
    env = dict(os.environ, LEAN_SYSROOT=str(tool), LEAN_PATH=os.pathsep.join(map(str, paths)))
    env["PATH"] = str(tool / "bin") + os.pathsep + env["PATH"]
    env.setdefault("LEAN_NUM_THREADS", "2")
    # Work away from the original project to avoid changing its sources and objects.
    with tempfile.TemporaryDirectory(prefix="positions-", dir=args.out.resolve().parent) as tmp:
        loc = Path(tmp) / "ranges.tsv"
        with loc.open("wb") as out:
            subprocess.run([tool / "bin/lean", "-DwarningAsError=true", HERE / "Ranges.lean"],
                           cwd=tmp, env=env, stdout=out, check=True)
        cmd = [sys.executable, "-B", HERE / "generate.py", src, args.out.resolve(),
               loc, report, obj]
        if args.preview:
            cmd.append("--preview")
        if args.require_matching_objects:
            cmd.append("--require-matching-objects")
        subprocess.run(cmd, check=True)


if __name__ == "__main__":
    main()
