# Offline Lean source browser

Open `Proof-guide.html` in a recent browser with JavaScript enabled. The file contains all 2,986 project sources, the reading guide and the project part of the reference graph. It works locally without a server, installation or network access.

Start with `PlainQuestion.lean`, which imports only mathlib. **See solution** opens `PlainHaefliger.solution`. The second endpoint, `DirectQuestion.extend`, extends maps from spheres with their exact boundary values in the internal fiber model. Neither endpoint assumes a geometric comparison theorem. The mathematical interpretation remains **unreviewed**.

Choose **All files** for an alphabetical index. Press `/` to search and `Esc` to return. Select an underlined line number to inspect a declaration. On small screens use **Proof data**. **Source only** marks a compiler location outside both dependency closures. Paths follow Lean references, while imports describe entire files. Generated names can share a position or lack one.

## Regeneration

Use Python 3.9 or later, the pinned Lean toolchain, a built mathlib checkout, project objects and the corresponding completed direct audit. From the project root, with the generator in `proof-browser/`, use a new output path.

```sh
python3 -B proof-browser/build.py --source . --objects build \
  --mathlib .lake/packages/mathlib --sysroot "$(lean --print-prefix)" \
  --audit direct-audit/verified --require-matching-objects --out new-guide.html
```

Adjust the paths for your build. The script checks the report inputs, source digests, local reference paths and reading links. The strict option requires identical compiled objects. Omit it to index the same source with positions from a different build. The guide flags any such differences under **Scope and checks**.

Regeneration reads existing proof data. Run the separate verification and audit tools to repeat the Lean checks. The original Lean declarations and their types are authoritative.
