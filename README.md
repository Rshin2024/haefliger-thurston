# The smooth Haefliger–Thurston conjecture

**Proposed proof · Lean 4 · Unreviewed research draft**

[Full manuscript](manuscript/Smooth-HT.pdf) · [Short geometric proof](manuscript/Direct-geometric-proof.pdf) · [Inspect the question](proof/PlainQuestion.lean#L144-L146) · [See the proof](proof/HTSmooth.lean#L18) · [Download the verification files](https://github.com/Rshin2024/haefliger-thurston/releases/tag/v0.1.0)

Let $\Gamma_q^\infty$ be the groupoid of germs of smooth local diffeomorphisms of $\mathbb R^q$. The proposed result is that the homotopy fiber

$$
F_q=\operatorname{hofib}\!\left(B\Gamma_q^\infty \xrightarrow{D} B\mathrm{GL}_q(\mathbb R)\right)
$$

is $2q$-connected for every $q\ge 0$. In particular, every continuous map $S^4\to F_2$ extends over $D^5$ with its original boundary values.

This addresses the **smooth** question in [§9.1 of the Nariman–Yazdi problem list](https://arxiv.org/pdf/2503.18274#page=31). The proof was developed with AI assistance. Machine checks establish the statements in the explicit model below. The interpretation of that model and the mathematical exposition await independent expert review. The result makes no claim for arbitrary finite differentiability.

## Reading the argument

The compactly supported transport calculation fills finite integral cycles through degree $q$. On a spatial rectangle, freeing one pair of opposite faces raises the filling range by one degree. Repeating this in all $q$ directions gives the range $2q$. A chart construction turns a sphere map into a cycle on the free cube and uses a filling to rule out the first nonzero homotopy class. Low degrees are handled separately.

| For this question | Start here |
|---|---|
| How are the germs, topology, normal map and path fiber defined? | [The one-file formulation](proof/PlainQuestion.lean) |
| Which statements include every basepoint and exact sphere extensions? | [The four main results](proof/HTSmooth.lean) |
| Where does each part of the argument enter the proof? | [Section-by-section guide](proof/Reading-map.md) |
| How do transport fillings imply connectivity? | [Short geometric proof](manuscript/Direct-geometric-proof.pdf) (34 pages) · [LaTeX source](manuscript/Direct-geometric-proof.tex) |
| Where is the integral calculation proved? | [Full manuscript](manuscript/Smooth-HT.pdf) (169 pages), §§2–19 · [LaTeX source](manuscript/Smooth-HT.tex) |
| How do the other conventions compare? | [Orthogonal classifier and ordinary composable arrows](proof/supplement/README.md) · [Orientation-preserving version](proof/orientation/README.md) |

Both articles use the AMS `amsart` class. See the [typesetting instructions](manuscript/README.md#typesetting) to rebuild the PDFs. The [original manuscripts](proof/) remain part of the archived proof project.

## Verification

The primary project in [proof/](proof/) matches the contents of the complete research archive. It uses Lean 4.34.0-rc1 and a [pinned public mathlib revision](https://github.com/leanprover-community/mathlib4/commit/274ed6d67d9b226c557813b9ce437574cccdce11). The result has no geometric premises. The reported foundational axioms are `propext`, `Classical.choice` and `Quot.sound`.

From a fresh clone, the following checks require only Python 3.9 or later. They verify file integrity and trace the recorded proof dependencies.

```sh
cd proof
python3 -B check_sources.py
python3 -B direct-audit/trace_path.py --path SmoothTransport.vanishing
```

For a new kernel check, follow the [build instructions](proof/README.md#reproduce-the-source-check). The [build log](proof/audit.txt), [two-theorem dependency audit](proof/direct-audit/verified/summary.json) and [export comparison](proof/independent/verified/results.json) record distinct checks. The audit covers connectivity and exact extension in the geometric model. The portable certificate covers the single statement `PlainHaefliger.solution`.

## Downloads

The [v0.1.0 prerelease](https://github.com/Rshin2024/haefliger-thurston/releases/tag/v0.1.0) includes a compact source archive, the complete project, the portable proof certificate, the offline source browser and source ports for Lean 4.34.1 and 4.37.1. The 4.37.1 package includes separate comparisons of all four results. Download the HTML guide and open it locally to explore the proof offline.

Use the [SHA-256 manifest](release-assets.sha256) to verify the downloads. The primary project also contains [checksums for its individual files](proof/SHA256SUMS).
