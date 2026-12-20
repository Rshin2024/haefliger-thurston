# Independent comparisons of the statements and proof terms

The challenge inside [crosscheck.py](crosscheck.py) specifies 38 theorem types. It builds against Mathlib and only five files from this archive, starting with [the question](../Uniform/Question.lean) and ending with [the maps that forget regularity](../Uniform/Forget.lean). Those files define the objects and maps under discussion. The challenge imports no classification theorem and the proof project never imports the challenge. Its proposed statements are axioms only in the question environment. Each must be justified by an actual proof in the solution export.

Both comparison programs run in verified mode. In addition to accepting all the original declarations, each must reject the following altered statements with a type mismatch at the indicated declaration.

| Changed claim | Modification |
|---|---|
| `RegularityProfile.first_failure` | Lower the claimed nonzero degree from $2d+2$ to $2d+1$ |
| `RegularityProfile.classification` | Replace the exceptional order one by order two |
| `RegularityProfile.every_pair` | Replace codimension one by codimension two |
| `FinitePerfect.factor_line` | Reverse the last two factors of the commutator word |
| `RegularityProfile.exact_first` | Lower the minimum in the nonzero degree from two to one |

Negative tests exercise the comparison of types. They do not establish mathematically that an altered proposition is false. The proof kernel checks proof terms, while interpreting the model and its quantifiers still calls for mathematical review.

The [report](../evidence/independent/results.json) records the checker results. The [source and object inventory](../evidence/independent/inventory.tsv) identifies each file in the compared build. Object hashes may be platform-dependent. The reproducible source archive omits the large export files. The optional `--lean4lean` check uses an additional implementation on the compiled objects, while the other checks operate on the plain-text exports.

## Reproduction

Complete the [primary verification](../README.md) first, keeping the `build` directory. Stay in the project root. Use the same mathlib checkout throughout. The steps here regenerate the exports and require several gigabytes of additional free space.

| Purpose | Required version |
|---|---|
| Source projects and exporter | [Lean 4.34.0-rc1](https://github.com/leanprover/lean4/releases/tag/v4.34.0-rc1), revision `3447a668783dbce1a8fdb97101dd067687b2b418` |
| Mathematical library | [mathlib at 274ed6d6](https://github.com/leanprover-community/mathlib4/commit/274ed6d67d9b226c557813b9ce437574cccdce11) |
| Format 3.1.0 text exporter | [lean4export at b18d673b](https://github.com/leanprover/lean4export/tree/b18d673bd29b476466a51a3be1012df2ed322b10) |
| Plain-text checkers | [Lean 4.37.1](https://github.com/leanprover/lean4/releases/tag/v4.37.1), revision `6be762c4573d467cf3159beda61a8e74cc269a36` |
| Additional object replay | [Lean4Lean at 0048ed71](https://github.com/digama0/lean4lean/tree/0048ed71e784ecb5344de3c056cc415e8564f016) with [version adjustments](lean4lean-versions.patch) |

With elan, Git, Python 3.9+ and standard compiler tools available, obtain the checkers and build the pinned exporter. Use the published Lean 4.37.1 distribution with the additional checkers. A minimal installation may lack them.

```sh
elan toolchain install leanprover/lean4:v4.37.1
SOURCE_LEAN="$(elan run leanprover/lean4:v4.34.0-rc1 lean --print-prefix)"
CHECKERS="$(elan run leanprover/lean4:v4.37.1 lean --print-prefix)"
git clone --depth 1 --branch v4.34.0-rc1 https://github.com/leanprover/lean4export.git tools/exporter
test "$(git -C tools/exporter rev-parse HEAD)" = b18d673bd29b476466a51a3be1012df2ed322b10 || exit 1
(cd tools/exporter && lake build lean4export)
```

For the optional additional replay, build the pinned Lean4Lean version. The patch adjusts the Lean and Batteries dependency versions to agree with the project and makes no changes to the checker's implementation.

```sh
git clone https://github.com/digama0/lean4lean.git tools/lean4lean
git -C tools/lean4lean checkout --detach 0048ed71e784ecb5344de3c056cc415e8564f016
git -C tools/lean4lean apply "$PWD/independent/lean4lean-versions.patch"
(cd tools/lean4lean && lake build lean4lean)
```

Run the verification with a new output directory. Omit the `--lean4lean` line to check only the text exports.

```sh
python3 -X utf8 -B independent/crosscheck.py \
  --mathlib .lake/packages/mathlib --objects build \
  --sysroot "$SOURCE_LEAN" --checkers "$CHECKERS" --workers 3 \
  --exporter "$PWD/tools/exporter/.lake/build/bin/lean4export" \
  --lean4lean "$PWD/tools/lean4lean/.lake/build/bin/lean4lean" \
  --out independent-run
```

The two compiler modes share a kernel implementation. Replaying an export and comparing its statement are separate checks. Review of the definitions and the mathematical interpretation of the statement remains important.
