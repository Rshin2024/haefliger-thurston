# The smooth proof in Lean

[Download the offline reader](https://github.com/Rshin2024/haefliger-thurston/raw/refs/heads/main/proof/Proof-guide.html) and open it in a browser with JavaScript enabled. The file contains 2,986 project sources, a reading order and the project portion of the audited reference graph. It needs no server or network connection.

## The two statements

[PlainQuestion.lean](../PlainQuestion.lean) defines the framed space with only Mathlib imports. Select **See solution** for `PlainHaefliger.solution`. The other theorem, `DirectQuestion.extend`, extends sphere maps with their prescribed boundary values. The homeomorphism `PlainHaefliger.fiberHomeo` identifies the two fiber models. The [correspondence with the paper](../Reading-map.md) gives section numbers and direct links to declarations.

## Navigation

Choose **All files** for the alphabetical index. Press `/` to search and `Esc` to return. Select an underlined line number to inspect the corresponding declaration. On small screens, **Proof data** opens the dependency panel. **Source only** marks positions outside both dependency closures. Paths follow references between declarations, while imports relate whole files.

## Regeneration

Use Python 3.9 or later, the pinned Lean toolchain, a built mathlib checkout, project objects and the corresponding completed direct audit. From the project root, with the generator in `proof-browser/`, use a new output path.

```sh
python3 -B proof-browser/build.py --source . --objects build \
  --mathlib .lake/packages/mathlib --sysroot "$(lean --print-prefix)" \
  --audit direct-audit/verified --require-matching-objects --out new-guide.html
```

Adjust the paths for your build. The script checks the report inputs, source digests, local reference paths and reading links. The strict option requires identical compiled objects. Omit it to index the same source with positions from a different build. The guide flags any such differences under **Scope and checks**.

Regeneration reads existing proof data. Run the separate verification and audit tools to repeat the Lean checks. The original Lean declarations and their types are authoritative.
