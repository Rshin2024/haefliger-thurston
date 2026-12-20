# Independent comparison of the exported smooth theorem

Theorem 1.1 of the [smooth manuscript](../Smooth-HT.pdf) is represented by `PlainHaefliger.solution : PlainHaefliger.Question`. The [one-file question](../PlainQuestion.lean) imports only mathlib. It includes degree zero and the endpoint in all codimensions. No Mather–Thurston, initial connectivity or geometric regularization hypothesis occurs in the target. The [second statement](../DirectQuestion.lean) on sphere extension is also proved in the project and audited by the separate [two-root procedure](../direct-audit/README.md).

## The question and the two exports

[The comparison program](crosscheck.py) copies the mathematical question alone to a fresh directory. It compiles that file and a short harness using only Lean and mathlib. The harness marks the target as an axiom to be justified in the other export. The solution is exported separately from `HTSmooth`, with the harness directory absent from its search path. The solution contains a theorem with a proof term. The comparison includes definitions referenced by the type. A second challenge increases the endpoint from `i ≤ 2*n` to `i ≤ 2*n+1`, preserving names.

The [recorded results](verified/results.json) include process statuses, file digests, environment details and timings. The [module inventory](verified/inventory.tsv) gives the SHA-256 hashes of the primary sources and of the corresponding compiled modules. Binary hashes can depend on the platform. The source file digest and exact statements are the main points of comparison.

## Reproduction

Complete the [primary verification](../README.md) first, keeping the `build` directory. Stay in the project root. Use the same mathlib checkout throughout. For the standalone verification certificate consult its own README instead. The steps here regenerate the exports and require several gigabytes of additional free space.

| Purpose | Required version |
| --- | --- |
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

The two toolchains serve distinct purposes. The checker toolchain is not used to compile the primary sources. To save memory reduce the number of workers. Use a clean build, since source digests and modification times alone do not establish how an object was produced.

## Reading the records

- [Con-leche](verified/con-leche.log) and [con-ron](verified/con-ron.log) run in `--verified --compare` mode. Each must accept the challenge and report that `PlainHaefliger.solution` is justified. The [first](verified/con-leche-negative.log) and [second](verified/con-ron-negative.log) negative runs must instead reject the definition of the changed question. A matching exit code without the expected diagnostic also fails the check. This test addresses statement matching. The known mathematical sharpness is a separate result.
- [Nanoda](verified/nanoda.log) checks the exported solution, configured to reject axioms beyond `propext`, `Classical.choice` and `Quot.sound`. The [configuration](verified/nanoda.json) records the natural number and string extensions. It does not compare the two statements.
- The [ordinary](verified/leanchecker.log) and [paranoid](verified/leanchecker-paranoid.log) executables check the same exported solution with two builds of the Lean checker. They share a kernel implementation. [Lean's build rules](https://github.com/leanprover/lean4/blob/v4.37.1/src/stdlib.make.in#L244-L255) specify the alternate link.
- [Lean4Lean](verified/lean4lean.log) runs a fresh object replay from `HTSmooth` and its imports. The plain-text proof export includes only the transitive dependencies needed for the one proof. Counts at different stages therefore need not agree.

The integrity checks identify the exported records. The comparison concerns the formal statement and depends on the executables and host used for replay. Source revision fields for external tools record expected provenance. Compare them against the checked-out revisions above.
