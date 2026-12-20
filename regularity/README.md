# Formal proofs for the differentiability classification

The [full article](../manuscript/regularity/Haefliger-Thurston.pdf) treats the normal map on the fat realizations of the Euclidean germ groupoid and the linear group. Its homotopy fiber uses paths with the compact-open topology. Appendix B records the relationship between the arguments in the paper and the formal development.

[Theorems A–C](../README.md#full-classification) · [Standalone model](models/Consecutive-arrows/Bare/Question.lean) · [Offline reader](https://github.com/Rshin2024/haefliger-thurston/raw/refs/heads/main/regularity/Proof-guide.html)

## Proof map

| Mathematical statement | Formal entry point |
| --- | --- |
| Framed path fiber | [Uniform.Question](lean/Uniform/Question.lean) and the [model audit](lean/Model.md) |
| Theorem A. Connectivity criterion | [Result.Main](lean/Result/Main.lean) and [Result.Models](lean/Result/Models.lean), including codimension zero |
| Part I. The fourth homotopy group of the plane | [The literal sphere counterexample](models/Consecutive-arrows/Bare/Answer.lean#L43) and [the fourth homotopy group](lean/Result/Obstruction.lean#L58) |
| Theorem B. First nonzero degree and rank | [Result.Exact](lean/Result/Exact.lean) and [the case of the line](lean/Pair/Answer.lean#L152) |
| Corollary 75.1. Change of regularity | [The forgetful map](lean/Uniform/Forget.lean) and [the obstruction to a smooth lift](lean/Result/Exact.lean#L111) |
| Theorem C. The critical order $r=n+1$ | [Commutators and paths](lean/Gap/Perfect.lean), [the line group](lean/Gap/Main.lean) and [connectivity](lean/Result/Critical.lean) through degree $n+1$ |
| Equivalent models | [Consecutive arrows](models/Consecutive-arrows/README.md) and the [orthogonal matrix group](models/Orthogonal/README.md) |

The primary project combines 2,986 original smooth modules, 2,452 finite-order modules and 43 common modules. The [source provenance](lean/provenance.json) records the two reversible namespace substitutions used when combining the projects. The original [smooth development](../proof/) remains independently buildable.

## Reproduce the checks

From the repository root, Python 3.9 or later can check the recorded files and evidence.

```sh
python3 -B regularity/check.py
```

For a fresh proof check, use the [pinned source build](lean/README.md#rebuild) from `regularity/lean`. Retain the `build` directory if you also want to check the supplemental models. These projects all use the same primary Mathlib revision.

```sh
cd regularity/lean
elan toolchain install leanprover/lean4:v4.34.0-rc1
lake exe cache get
python3 -B -X utf8 verify.py --mathlib .lake/packages/mathlib --workers 3 --objects build --fresh Result.Exact
```

To verify both comparisons from that same directory, use the following commands. The orthogonal supplement calls the primary project `t1`.

```sh
python3 -B ../models/Consecutive-arrows/verify.py --project . --objects build \
  --mathlib .lake/packages/mathlib --out ../models/Consecutive-arrows/bare-run --fresh
python3 -B ../models/Orthogonal/verify.py --t1 . --objects build \
  --mathlib .lake/packages/mathlib --jobs 2 --fresh
```

The [comparison instructions](lean/independent/README.md) give the pinned exporter and checker versions. The [review notes](REVIEW.md) explain how to read a successful comparison. The additional checks in [evidence](evidence/) cover the ordinary Lake build, verification of the two portable certificates, and integrity of the original collected volume and reader.

## Articles and verification archives

The [current papers](../manuscript/README.md) and the [offline reader](Proof-guide.html) use the journal editions. The [journal manifest](evidence/journal-editions.json) records the page counts and digests of the papers. The comparison of 306 original pages in [volume-integrity.json](evidence/volume-integrity.json) belongs to the v0.2.0 archive.

The following links retain the versioned proof distributions.

| Goal | Release asset |
| --- | --- |
| Original collected edition and both proof projects | [Complete collection](https://github.com/Rshin2024/haefliger-thurston/releases/download/v0.2.0/Haefliger-Thurston-complete.zip) |
| Five statements for the plane counterexample | [Plane certificate](https://github.com/Rshin2024/haefliger-thurston/releases/download/v0.2.0/Counterexample-C2-certificate.zip) |
| Replay the classification, ranks and change-of-order statements | [Full certificate](https://github.com/Rshin2024/haefliger-thurston/releases/download/v0.2.0/Regularity-Theorem-certificate.zip) |
| Rebuild in Lean 4.37.1 | [Stable project](https://github.com/Rshin2024/haefliger-thurston/releases/download/v0.2.0/RegularityTheorem-Lean-4.37.1.zip) |
| Check one stage in isolation | [Index of the 19 focused projects and certificates](focused-projects.md) and [their archive](https://github.com/Rshin2024/haefliger-thurston/releases/download/v0.2.0/Focused-projects.zip) |

Each certificate includes its own `check.py` and instructions. The small certificate proves nontriviality of the fourth homotopy group. Use the full certificate for its rational rank. The [SHA-256 manifest](../release-assets.sha256) covers the 16 original v0.2.0 assets. To verify the complete set from the repository root using the GitHub CLI, choose a new download directory and run

```sh
gh release download v0.2.0 --dir regularity/build/downloads
python3 -B regularity/check.py --downloads regularity/build/downloads
```
