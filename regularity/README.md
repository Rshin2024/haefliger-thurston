# Formal proofs and verification

Start with the [classification and counterexample](../README.md) or the [collected papers](../manuscript/regularity/Haefliger-Thurston.pdf). The proofs use the usual Euclidean germ topology, the fat realization of each nerve and the compact-open path fiber. This is an AI-assisted research draft awaiting independent peer review.

## Proof map

| Question | Formal entry point |
| --- | --- |
| What space is being tested? | [Uniform.Question](lean/Uniform/Question.lean) and the [model audit](lean/Model.md) |
| Which pairs satisfy the bound? | [Result.Main](lean/Result/Main.lean) and [Result.Models](lean/Result/Models.lean), including codimension zero |
| What fails on the plane? | [The literal sphere counterexample](models/Consecutive-arrows/Bare/Answer.lean#L43) and [the fourth homotopy group](lean/Result/Obstruction.lean#L58) |
| Which degree fails first, and what is its rank? | [Result.Exact](lean/Result/Exact.lean) and [the case of the line](lean/Pair/Answer.lean#L152) |
| What happens when differentiability is forgotten? | [The forgetful map](lean/Uniform/Forget.lean) and [the obstruction to a smooth lift](lean/Result/Exact.lean#L111) |
| Where is the critical order $r=n+1$ handled? | [Commutators and paths](lean/Gap/Perfect.lean), [the line group](lean/Gap/Main.lean) and [connectivity through degree $n+1$](lean/Result/Critical.lean) |
| How do the other conventions compare? | [Consecutive arrows](models/Consecutive-arrows/README.md) and the [orthogonal matrix group](models/Orthogonal/README.md) |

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

The [comparison instructions](lean/independent/README.md) give the pinned exporter and checker versions. The [review notes](REVIEW.md) explain how to read a successful comparison. The additional checks in [evidence](evidence/) cover the ordinary Lake build, verification of the two portable certificates, and integrity of the collected volume and offline reader.

## Which download do I need?

| Goal | Release asset |
| --- | --- |
| Read all the arguments and obtain both proof projects | [Complete collection](https://github.com/Rshin2024/haefliger-thurston/releases/download/v0.2.0/Haefliger-Thurston-complete.zip) |
| Check just the refutation with five targets | [Plane certificate](https://github.com/Rshin2024/haefliger-thurston/releases/download/v0.2.0/Counterexample-C2-certificate.zip) |
| Replay the classification, ranks and change-of-order statements | [Full certificate](https://github.com/Rshin2024/haefliger-thurston/releases/download/v0.2.0/Regularity-Theorem-certificate.zip) |
| Rebuild in Lean 4.37.1 | [Stable project](https://github.com/Rshin2024/haefliger-thurston/releases/download/v0.2.0/RegularityTheorem-Lean-4.37.1.zip) |
| Check one stage in isolation | [Index of the 19 focused projects and certificates](focused-projects.md) and [their archive](https://github.com/Rshin2024/haefliger-thurston/releases/download/v0.2.0/Focused-projects.zip) |

Each certificate includes its own `check.py` and instructions. The small certificate proves nontriviality of the fourth homotopy group. Use the full certificate for its rational rank. The [SHA-256 manifest](../release-assets.sha256) covers every downloadable research file. To verify the complete set from the repository root using the GitHub CLI, choose a new download directory and run

```sh
gh release download v0.2.0 --dir regularity/build/downloads
python3 -B regularity/check.py --downloads regularity/build/downloads
```
