# The smooth Haefliger–Thurston conjecture

[Complete proof, 191 pages](Smooth-HT.pdf) · [Geometric argument, 39 pages](Direct-geometric-proof.pdf) · [Section guide](Reading-map.md) · [Lean source browser](https://github.com/Rshin2024/haefliger-thurston/raw/refs/heads/main/proof/Proof-guide.html)

**Theorem 1.1.** Let $F_n$ be the homotopy fiber of the derivative map for germs of smooth local diffeomorphisms of $\mathbb R^n$. For every $n\ge0$, the space $F_n$ is $2n$-connected. For $n\ge1$ and $0\le i\le 2n$, every continuous map $S^i\to F_n$ extends over the ball with its prescribed boundary values.

In codimension two this gives extension from $S^4$ to $D^5$, the first case beyond the classical bound in [Question 9.1 of the Nariman–Yazdi list](https://arxiv.org/pdf/2503.18274#page=31). The proof uses integral chains of smooth transports. It assumes no geometric comparison or classification theorem. The project was developed with AI assistance.

## Where to begin

The [full paper](Smooth-HT.tex) proves the integral calculation in §§2–19. The [geometric argument](Direct-geometric-proof.tex) begins from that calculation. Its §§2–11 correspond to §§20–29 in the full paper. The [section guide](Reading-map.md) identifies the relevant Lean declarations.

| Supplement | Mathematical content | Source |
| --- | --- | --- |
| [From local leaves to global transport](From-plaques-to-transport.pdf) | Transport on a simplex and the law of composition | [LaTeX](From-plaques-to-transport.tex) |
| [Spatial cutting and free faces](Free-faces.pdf) | The gain of one degree for each pair of free faces | [LaTeX](Free-faces.tex) |
| [Normal framings and relative lifting](What-a-framing-remembers.pdf) | Relative lifting through dimension $2n+1$ | [LaTeX](What-a-framing-remembers.tex) |
| [Rotating a normal frame](Frame-orbits.pdf) | The rank-six orbit theorem and its conditional geometric consequences | [LaTeX](Frame-orbits.tex) |

The file [PlainQuestion.lean](PlainQuestion.lean) specifies the germ topology, realizations, normal derivative, framing path and quantifiers using only five Mathlib imports. The proof in [HTSmooth.lean](HTSmooth.lean) has type `PlainHaefliger.Question`. Its name is `PlainHaefliger.solution`. The same file gives the arbitrary-basepoint and sphere-extension statements.

The [offline browser](Proof-guide.html) indexes 2,986 source files and the paths from the two audited theorems to their dependencies. Download the file and open it locally. It makes no network requests.

## The passage from degree $n$ to degree $2n$

The compact-support calculation fills integral transport cycles in positive degrees through $n$. On an $n$-rectangle this is the condition with all faces marked. Removing the prescription on one pair of opposite faces permits cuts at intermediate levels. A single cut produces two free ends. Multiple cuts also produce internal strips governed by the preceding vanishing bound. The integral union argument gains one degree for each free direction, giving the range through $2n$ on the unmarked cube.

A finite collection of germ charts and linear frames represents a spherical test map up to free homotopy. A smooth thickening gives a cycle in the free cube. A finite filling on a sufficiently fine subdivision forces the first possible nonzero homotopy class to vanish. The initial range and the fundamental group in codimension one are treated separately.

| Proof component | Source |
| --- | --- |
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

Use Git, Python 3.9 or newer, and elan. The primary source version is Lean 4.34.0-rc1 on [the public mathlib commit 274ed6d6](https://github.com/leanprover-community/mathlib4/commit/274ed6d67d9b226c557813b9ce437574cccdce11). Run the commands in the `proof` directory of this repository or at the root of the extracted smooth project. The first command checks source integrity, including all modules imported from the root and the recorded summary. Installing the toolchain and fetching the dependencies may require network access. The Python verification itself works offline.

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

The [audit procedure](direct-audit/README.md) walks the proof bodies and their dependencies, checks alternate proposition templates and performs two replays using separate empty kernel environments with the same kernel implementation. Wrong variants include omitting degree $2n$, changing the derivative to a constant map, ignoring the boundary values, and adding an extra hypothesis. The [report](direct-audit/verified/summary.json) records 106,987 declarations for connectivity, 106,863 for sphere extension and 107,009 in their union. Most declarations occur in both. The proof dependencies use only the standard axioms `propext`, `Classical.choice` and `Quot.sound`.

### Compare the question with the proof

The [independent verification instructions](independent/README.md) explain how to export the solution and compile the question in a separate directory with only mathlib on its dependency path. The separate checker toolchain uses Lean 4.37.1. The export comparison in this folder concerns `PlainHaefliger.solution`. The preceding two-root kernel audit also covers `DirectQuestion.extend`. The comparison tools must accept the original and reject a challenge with bound $2n+1$. The check records and tool hashes are in [the independent report](independent/verified/results.json). The verification was run on Apple Silicon macOS. Linux execution was not tested here. The optional certificate carries the complete portable proof export so that readers can run the comparison without constructing the source project.

### Check additional consequences

The [supplement](supplement/README.md) proves the statement also with the ordinary consecutive-arrow nerve and the orthogonal matrix classifier, and gives the degree-transfer result for an arbitrary input filling range. It also proves extension for relative CW pairs through dimension 2n+1 and uniqueness up to relative homotopy through dimension 2n. The [derivative lifting theorem](supplement/DerivativeAnswer.lean) and [induced group maps](supplement/DerivativeGroups.lean) make the corresponding statements about the normal classifier precise. It covers the frame orbit through rank five and an explicit filling example. It has a separate entry point. No module of the primary proof imports this directory.

The [orientation supplement](orientation/README.md) gives a strong deformation retraction of the framed fiber onto the version with both nerves restricted to positive determinant. The formal statement for exact extensions concerns continuous classifying maps. Recovering the original smooth boundary germ is a separate argument in §29 of the paper.

## Integrity

The [current manifest](SHA256SUMS) covers the files in this directory, including the journal editions. The [original release digests](../releases/v0.1.0.sha256) identify the archived downloads.

Run `shasum -a 256 -c SHA256SUMS` here, or `sha256sum -c SHA256SUMS` on Linux. For an older ZIP, verify its release digest and use the manifest inside that ZIP. These checks detect changes to the distributed bytes. The proof checks above operate on statements and proof terms.
