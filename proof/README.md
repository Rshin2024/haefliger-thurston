# The smooth Haefliger–Thurston conjecture

**Unreviewed computer-assisted research draft.** This proof was developed with AI assistance. It concerns the smooth groupoid in [Question 9.1 of the Nariman–Yazdi list](https://arxiv.org/pdf/2503.18274#page=31). No claim of outside peer review, publication or priority is made.

**Result.** For every n, the homotopy fiber of the map induced by the derivative of smooth local diffeomorphisms of real n-space is 2n-connected. The result includes all basepoints and the path component set in degree zero. For n positive, any continuous map from a sphere of dimension at most 2n extends over the round ball with its prescribed boundary values. In particular this covers the four-sphere in codimension two.

The final proof is direct. It takes no geometric comparison or classification result as a hypothesis. The ordinary interpretation of the classifying space, the geometric consequences and the known sharpness beyond the endpoint should be reviewed separately. This is a result in smooth regularity.

## Where to begin

1. Read [PlainQuestion.lean](PlainQuestion.lean). It contains the entire model and question in one file with only five imports from mathlib. Check the topology on the germs, both realizations, the derivative, the two path endpoints, and the final quantifiers.
2. Open [HTSmooth.lean](HTSmooth.lean). The theorem `PlainHaefliger.solution` of type `PlainHaefliger.Question` is the target in the independently checkable proof certificate. The same file includes the arbitrary-point and sphere-extension theorems.
3. Open [Proof-guide.html](Proof-guide.html) locally. It has the complete primary Lean sources, an index and paths from the two audited proof terms to what they use. The guide performs no network requests.
4. See [the full paper](Smooth-HT.pdf), [the shorter geometric argument](Direct-geometric-proof.pdf), and [a ten-page study note on the cutting theorem](Free-faces.pdf). The shorter paper takes the integral calculation as a lemma. The proof in this project includes that calculation.
5. The [section guide](Reading-map.md) links the mathematics to the source, including selected direct proof references through the integral calculation.
6. [A second ten-page note](What-a-framing-remembers.pdf) explains why connectivity through 2n is equivalent to relative lifting through 2n+1. Its separate small project proves that equivalence without importing the answer.

## Why the dimension doubles

The compactly supported calculation fills every positive-degree integral transport cycle through the spatial dimension. On a spatial rectangle, marking all its faces gives that calculation. Freeing a coordinate lets one cut cycles at intermediate slices. Every individual cut has two free ends. Multiple cuts also produce internal strips, which need the preceding range. An integral chain argument gains one degree each time a pair of opposite sides is freed. The cube with no marked sides fills through degree 2n.

A finite set of germ charts and their compatible linear frames represent any spherical test map up to homotopy. A smooth spatial thickening gives a cycle in that cube. A finite filling, read on a sufficiently fine subdivision, detects the first possible nonzero homotopy class and forces it to vanish. Connectivity in the initial range and the fundamental group in codimension one are proved separately.

| Proof component | Source |
|---|---|
| Independent space and equivalence | [PlainQuestion](PlainQuestion.lean), [PlainCompare](PlainCompare.lean) |
| Final assembly and all-point statement | [DirectAnswer](DirectAnswer.lean), [DirectCore](DirectCore.lean) |
| Exact sphere extension | [DirectQuestion](DirectQuestion.lean), [DirectSpheres](DirectSpheres.lean) |
| Finite chart extraction | [ReadCut](ReadCut.lean), [LiftFrame](LiftFrame.lean) |
| Smooth thickening and compatible transports | [FrameThick](FrameThick.lean), [FrameTrackFaces](FrameTrackFaces.lean) |
| Lower groups and rank one | [FrameDirect](FrameDirect.lean), [RankOne](RankOne.lean) |
| Transfer from cube fillings | [Above](Above.lean), [AboveDetect](AboveDetect.lean) |
| Spatial cuts and free ends | [Fold](Fold.lean), [FoldEnd](FoldEnd.lean), [BoxCycle](BoxCycle.lean) |
| Passage to compact transport | [BoxCompact](BoxCompact.lean), [PlaqueExtend](PlaqueExtend.lean) |
| Integral chain theorem | [TransportStatement](TransportStatement.lean), [TransportExact](TransportExact.lean), [TransportHomology](TransportHomology.lean) |
| Simultaneous induction | [SmoothPlotVanishing](SmoothPlotVanishing.lean), [FinishInduction](FinishInduction.lean) |

## Reproduce the source check

Use Git, Python 3.9 or newer, and elan. The primary source version is Lean 4.34.0-rc1 on [the public mathlib commit 274ed6d6](https://github.com/leanprover-community/mathlib4/commit/274ed6d67d9b226c557813b9ce437574cccdce11). Start in the extracted directory. The first command checks source integrity, including all modules imported from the root and the recorded summary. Installing the toolchain and fetching the dependencies may require network access. The Python verification itself works offline.

```sh
python3 -X utf8 -B check_sources.py
elan toolchain install leanprover/lean4:v4.34.0-rc1
SOURCE_LEAN="$(elan run leanprover/lean4:v4.34.0-rc1 lean --print-prefix)"
MATHLIB_NO_CACHE_ON_UPDATE=1 lake update
lake exe cache get $(cat mathlib-modules.txt)
python3 -X utf8 -B verify.py --mathlib .lake/packages/mathlib \
  --lean "$SOURCE_LEAN/bin/lean" --workers 3 --objects build --fresh HTSmooth
```

If you already have a clean, built checkout at this exact revision, supply it with `--mathlib` and skip the two Lake commands. Use a new directory for the project objects. If the cache is unavailable, the same mathlib modules can be built from source with `lake build $(sed 's/^/+/' mathlib-modules.txt)` after the update. This can take substantially longer.

The script compiles all local sources, treats enabled warnings as errors, checks the number and content of axiom reports and replays the named module and its imports. A full build is substantial. Reduce the worker count to one if needed. Omit `--objects build` to use a temporary directory only if you do not intend to run the additional audits.

[The primary log](audit.txt) records 2,986 source modules and 27 requested axiom reports. The [source inventory in the audit](direct-audit/verified/summary.json) counts 269,623 lines. The query count comes from explicit requests in the sources. The verifier checks the declarations of all the compiled modules. Read the theorem types as well. Proof hypotheses are part of a theorem's type and do not appear as logical axioms.

### Check the exact dependencies

After retaining the compiled objects as above, run the following command with a new output directory.

```sh
python3 -B direct-audit/audit.py --source . --objects build \
  --mathlib .lake/packages/mathlib --sysroot "$SOURCE_LEAN" \
  --strict-mtime --out local-audit \
  --expect-sources 47186a975d1bbc02576a94bc504eab83513b15cf03159b29e20d1d50fbb0a268
```

The [audit procedure](direct-audit/README.md) walks the proof bodies and their dependencies, checks alternate proposition templates and performs two replays using separate empty kernel environments with the same kernel implementation. Wrong variants include omitting degree 2n, changing the derivative to a constant map, ignoring the boundary values, and adding an extra hypothesis. The [report](direct-audit/verified/summary.json) records 106,987 declarations for connectivity, 106,863 for sphere extension and 107,009 in their union. Most declarations occur in both. The proof dependencies use only the standard axioms `propext`, `Classical.choice` and `Quot.sound`.

### Compare the question with the proof

The [independent verification instructions](independent/README.md) explain how to export the solution and compile the question in a separate directory with only mathlib on its dependency path. The separate checker toolchain uses Lean 4.37.1. The export comparison in this folder concerns `PlainHaefliger.solution`. The preceding two-root kernel audit also covers `DirectQuestion.extend`. The comparison tools must accept the original and reject a challenge with bound 2n+1. The check records and tool hashes are in [the independent report](independent/verified/results.json). The verification was run on Apple Silicon macOS. Linux execution was not tested here. The optional certificate carries the complete portable proof export so that readers can run the comparison without constructing the source project.

### Check additional consequences

The [supplement](supplement/README.md) proves the statement also with the ordinary consecutive-arrow nerve and the orthogonal matrix classifier, and gives the degree-transfer result for an arbitrary input filling range. It also proves extension for relative CW pairs through dimension 2n+1 and uniqueness up to relative homotopy through dimension 2n. The [derivative lifting theorem](supplement/DerivativeAnswer.lean) and [induced group maps](supplement/DerivativeGroups.lean) make the corresponding statements about the normal classifier precise. It covers the frame orbit through rank five and an explicit filling example. It has a separate entry point. No module of the primary proof imports this directory.

The [orientation supplement](orientation/README.md) gives a strong deformation retraction of the framed fiber onto the version with both nerves restricted to positive determinant. The formal statement for exact extensions concerns continuous classifying maps. Recovering the original smooth boundary germ is a separate argument in §29 of the paper.

## Integrity

Check the SHA-256 of the ZIP against the independently supplied digest. Within this folder `shasum -a 256 -c SHA256SUMS`, or `sha256sum -c SHA256SUMS` on Linux, then checks the extracted files. Internal checksums detect accidental changes. They do not establish authorship. The ZIP contains source and evidence, with compiled modules and dependency caches excluded.
