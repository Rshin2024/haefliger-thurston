"""Validate the checked-in distributions and recorded evidence, without compiling Lean."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
REPO = HERE.parent
PROOF = HERE / "lean"
MODELS = HERE / "models"
EVIDENCE = HERE / "evidence"


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def digest(path):
    value = sha256()
    with path.open("rb") as handle:
        for chunk in iter(lambda: handle.read(1 << 20), b""):
            value.update(chunk)
    return value.hexdigest()


def read(path):
    return json.loads(path.read_text(encoding="utf-8"))


def manifest(path, root):
    root = root.resolve()
    entries = {}
    for row in path.read_text(encoding="utf-8").splitlines():
        expected, name = row.split("  ", 1)
        require(name not in entries, f"Duplicate name in {path}: {name}")
        target = root / name
        require(target.is_file() and not target.is_symlink() and
                target.resolve().is_relative_to(root), f"Missing or indirect file: {target}")
        require(digest(target) == expected, f"Checksum mismatch: {target}")
        entries[name] = expected
    require(entries, f"Empty manifest: {path}")
    return entries


def models():
    manifest(MODELS / "SHA256SUMS", MODELS)
    for name in ("Consecutive-arrows", "Orthogonal"):
        manifest(MODELS / name / "SHA256SUMS", MODELS / name)
    inputs = digest(PROOF / "sources.json")
    bare = read(MODELS / "Consecutive-arrows/evidence/record.json")
    require(bare["status"] == "passed" and len(bare["targets"]) == 9 and
            bare["sources"] == inputs, "Wrong consecutive-arrow verification record")
    for name in ("con-leche", "con-ron"):
        for case, code in (("original", 0), ("degree", 1), ("charts", 1), ("faces", 1)):
            require(bare["checks"][name + "-" + case]["exit"] == code,
                    f"Unexpected comparison result for {name} {case}")
    ortho = MODELS / "Orthogonal"
    require(read(ortho / "manifest.json")["t1_sources_sha256"] == inputs,
            "Orthogonal proof used different primary inputs")
    log = (ortho / "logs/rebuild.log").read_text(encoding="utf-8")
    require("Fresh kernel check passed." in log and "PASS 27 local modules" in log,
            "Incomplete orthogonal proof check")
    print("Verified the two supplemental models and their recorded checks.")


def release_papers():
    """Match the 306-page comparison to its original releases, not to later typesetting."""
    volume = read(EVIDENCE / "volume-integrity.json")
    require(volume["pages"] == len(volume["rendered_at_1480"]) == 306,
            "Incomplete volume comparison report")
    parts = {"Guide": "All-orders", "Plane": "Counterexample-C2", "Exact": "First-degree",
             "Sharp": "Sharp-range", "Critical": "Critical-order", "Finite": "Finite-regularity"}

    def release_digests(path):
        return {file: sha for sha, file in
                (line.split("  ", 1) for line in path.read_text(encoding="utf-8").splitlines())}

    early = release_digests(REPO / "releases/v0.1.0.sha256")
    original = release_digests(REPO / "release-assets.sha256")
    require(early["Smooth-HT.pdf"] == volume["parts"]["Smooth"],
            "Original smooth manuscript differs from the collected edition")
    for key, name in parts.items():
        require(original[name + ".pdf"] == volume["parts"][key],
                f"Original paper differs from the collected edition: {name}")
    require(original["Haefliger-Thurston.pdf"] == volume["volume"], "Original volume changed")
    print("Matched the archived 306-page comparison to the original release digests.")


def journal_papers(files):
    """The repository manifest has already checked the bytes of every edition and copy."""
    editions = read(EVIDENCE / "journal-editions.json")["papers"]
    expected = {
        "manuscript/regularity/" + name for name in
        ("Haefliger-Thurston", "All-orders", "Counterexample-C2", "Critical-order",
         "Finite-regularity", "Sharp-range", "First-degree")
    }
    expected.update({"manuscript/Smooth-HT", "manuscript/Direct-geometric-proof",
                     "proof/Frame-orbits", "proof/Free-faces",
                     "proof/From-plaques-to-transport", "proof/What-a-framing-remembers"})
    require(set(editions) == expected, "Incomplete journal edition index")
    for stem, item in editions.items():
        for ext in ("pdf", "tex"):
            file = f"{stem}.{ext}"
            require(files[file] == item[ext + "_sha256"], f"Edition mismatch: {file}")
            if stem in {"manuscript/Smooth-HT", "manuscript/Direct-geometric-proof"}:
                other = "proof/" + Path(file).name
                require(files[other] == files[file], f"Manuscript copies differ: {file}")
    print(f"Verified {len(expected)} journal editions, their LaTeX sources and the smooth copies.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--downloads", type=Path, help="Directory containing the release assets")
    args = parser.parse_args()
    files = manifest(EVIDENCE / "repository-files.sha256", REPO)
    subprocess.run([sys.executable, "-X", "utf8", "-B", str(PROOF / "audit_files.py")],
                   cwd=PROOF, check=True)
    models()
    release_papers()
    journal_papers(files)
    if args.downloads:
        checked = manifest(REPO / "release-assets.sha256", args.downloads)
        print(f"Verified {len(checked)} release downloads.")
    print("Integrity checks passed. See regularity/README.md to rerun the proof checks.")


if __name__ == "__main__":
    main()
