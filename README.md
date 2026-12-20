# Haefliger–Thurston connectivity by differentiability order

**AI-assisted research draft · Lean 4 · Awaiting independent peer review**

[10-page overview](manuscript/regularity/All-orders.pdf) · [Plane counterexample](manuscript/regularity/Counterexample-C2.pdf) · [Collected proofs](manuscript/regularity/Haefliger-Thurston.pdf) · [Offline proof reader](https://github.com/Rshin2024/haefliger-thurston/releases/download/v0.2.0/Haefliger-Thurston-Guide.html) · [All downloads](https://github.com/Rshin2024/haefliger-thurston/releases/tag/v0.2.0)

**The conjectured bound holds for smooth germs. The assertion for all differentiability orders fails already for twice continuously differentiable germs of the plane.** In codimension two, every map from the four-sphere to the smooth framed space extends over the five-ball. At order two there are continuum many pairwise freely nonhomotopic maps with no such extension.

## Full classification

Let $\Gamma_n^r$ be the étale groupoid of germs of local $C^r$ diffeomorphisms of $\mathbb R^n$. Its framed classifying space is the homotopy fiber of the normal derivative map

$$
F_n^r = \operatorname{hofib}\left(B\Gamma_n^r \xrightarrow{BD} B\mathrm{GL}_n(\mathbb R)\right).
$$

For positive codimension $n$ and $r \in \lbrace 1,2,3,\ldots\rbrace \cup \lbrace \infty\rbrace$, the result in this project is

$$
F_n^r \text{ is } 2n\text{-connected}
\quad\Longleftrightarrow\quad
n=1 \quad\text{or}\quad r=1 \quad\text{or}\quad r=\infty.
$$

The bound **includes degree $2n$**. It holds at every basepoint precisely in these cases. Equivalently, every continuous map $S^i\to F_n^r$ for $0\le i\le 2n$ extends over the closed ball with its prescribed boundary values.

| Case | Conclusion |
| --- | --- |
| $n=0$ | The fiber is contractible at every allowed order. |
| $r=1$ | All homotopy groups vanish in every codimension. |
| $r=\infty$ | The bound holds in every codimension. |
| $n=1$, finite $r\ge 2$ | The first nonzero group occurs in degree three, beyond the cutoff of two. |
| $n\ge 2$, finite $r\ge 2$ | The first nonzero group occurs at or before $2n$. |

The [regularity-dependent formulation](https://doi.org/10.1112/S0010437X24007498) and [Nariman’s survey, Conjecture 2.1](https://arxiv.org/html/2401.04047v2#S2) give the broader question. [Question 9.1 in the Nariman–Yazdi problem list](https://arxiv.org/pdf/2503.18274#page=31) asks about smooth germs. Here $\infty$ means smooth differentiability. Fractional Hölder orders, real analytic germs and the topological category at order zero are outside the stated classification.

[Pointwise criterion](regularity/lean/Result/Main.lean#L14) · [All basepoints](regularity/lean/Result/Main.lean#L38) · [Sphere extensions](regularity/lean/Result/Main.lean#L47) · [Codimension zero](regularity/lean/Result/Models.lean#L13)

## Counterexample in the plane

Take $n=r=2$. The space $F_2^2$ is three-connected, and at every basepoint $x$,

$$
\dim_{\mathbb Q}\left(\pi_4(F_2^2,x)\otimes_{\mathbb Z}\mathbb Q\right)=2^{\aleph_0}.
$$

In particular, $\pi_4(F_2^2,x)\ne 0$. Since $4=2n$, this single case disproves the universal assertion. The [standalone Lean statement](regularity/models/Consecutive-arrows/Bare/Answer.lean#L43-L61) expresses the failure directly as a map on the unit sphere in $\mathbb R^5$ that has no extension to its closed unit ball. The existence proof is nonconstructive.

The proof starts with small commuting diffeomorphisms $f,g$ with disjoint moved sets. The difference $[f\mid g]-[g\mid f]$ is a cycle in the discrete bar complex. Oscillating test functions detect an obstruction to bounded fillings of sequences of these cycles. A Baire category argument then produces individual cycles admitting no finite filling. Two interpolating triangles lift each such cycle to the compactly supported family complex. The geometric comparison shifts degree two to degree four.

[10-page proof](manuscript/regularity/Counterexample-C2.pdf) · [Nonzero group and rank](regularity/models/Consecutive-arrows/Bare/Answer.lean#L28-L42) · [Small proof certificate](https://github.com/Rshin2024/haefliger-thurston/releases/download/v0.2.0/Counterexample-C2-certificate.zip)

## Exact first nonzero degree

For $n\ge 1$ and **finite integers** $r\ge 2$, put

$$
k(n,r)=n+\max\left\lbrace 2,\left\lceil\frac{n}{r-1}\right\rceil\right\rbrace.
$$

Every homotopy group below $k=k(n,r)$ vanishes. At degree $k$ the homotopy group has cardinality, integral rank and rational rank $2^{\aleph_0}$. It contains a free abelian subgroup of this rank. The first positive integral singular homology group occurs in the same degree and has the same rank.

| Codimension $n$ | Cutoff $2n$ | First degree at $C^2$ | At $C^3$ | At $C^4$ |
| ---: | ---: | ---: | ---: | ---: |
| 1 | 2 | 3 | 3 | 3 |
| 2 | 4 | 4 | 4 | 4 |
| 3 | 6 | 6 | 5 | 5 |
| 4 | 8 | 8 | 6 | 6 |
| 5 | 10 | 10 | 8 | 7 |

For $n\ge2$, equality $k=2n$ holds precisely when $n=2$ or $r=2$. The first obstructed spheres cannot be lifted from the smooth fiber even up to free homotopy. They extend after forgetting to $C^1$, and at every lower integer order whose first nonzero degree is strictly larger.

[Proof of the formula](manuscript/regularity/First-degree.pdf) · [First degree](regularity/lean/Result/Exact.lean#L16) · [Ranks and free subgroup](regularity/lean/Result/Exact.lean#L31) · [Singular homology](regularity/lean/Result/Exact.lean#L53) · [Change of order](regularity/lean/Result/Exact.lean#L111)

## Reading the proofs

The [306-page volume](manuscript/regularity/Haefliger-Thurston.pdf) has a linked contents page. The plane proof begins on volume page 12. The [manuscript index](manuscript/regularity/README.md) lists each paper with its LaTeX source.

| What to inspect | Where to start |
| --- | --- |
| Germ topology, the derivative and the framing path | [Standalone question with only Mathlib imports](regularity/models/Consecutive-arrows/Bare/Question.lean) |
| Comparison of ordinary strings with the main model | [Face rules](regularity/models/Consecutive-arrows/Bare/Faces.lean) and [homeomorphism of fibers](regularity/models/Consecutive-arrows/Bare/Derivative.lean) |
| The orthogonal normal classifier $BO(n)$ | [Comparison of the two fibers](regularity/models/Orthogonal/README.md) |
| The lower bound and the critical case $r=n+1$ | [Strict vanishing](manuscript/regularity/Sharp-range.pdf) and [critical order](manuscript/regularity/Critical-order.pdf) |
| Higher-dimensional cycles and the $C^1$ case | [Finite differentiability](manuscript/regularity/Finite-regularity.pdf) |
| The smooth theorem | [Full AMS manuscript](manuscript/Smooth-HT.pdf), [short geometric proof](manuscript/Direct-geometric-proof.pdf) and [reading map](proof/Reading-map.md) |

## Verification

The [primary Lean project](regularity/lean/) contains 5,481 modules. Both this project and the [Lean 4.37.1 port](https://github.com/Rshin2024/haefliger-thurston/releases/download/v0.2.0/RegularityTheorem-Lean-4.37.1.zip) passed clean builds and fresh kernel replays. Two comparison programs accepted all 38 separately compiled statements and rejected each of five deliberate changes. The reported foundational axioms are `propext`, `Classical.choice` and `Quot.sound`.

From a fresh clone, check the distributed files and recorded evidence with Python 3.9 or later.

```sh
python3 -B regularity/check.py
```

For a new proof replay, unpack the [full certificate](https://github.com/Rshin2024/haefliger-thurston/releases/download/v0.2.0/Regularity-Theorem-certificate.zip) and run the following in its directory with a full Lean 4.37.1 installation. A Mathlib checkout is unnecessary for this replay.

```sh
CHECKERS="$(elan run leanprover/lean4:v4.37.1 lean --print-prefix)"
python3 -X utf8 -B check.py --sysroot "$CHECKERS" --jobs 3 --full
```

See the [verification guide](regularity/README.md), [recorded comparisons](regularity/lean/evidence/independent/results.json) and [review notes](regularity/REVIEW.md). Machine checks establish the formal statements in the specified models. Independent expert review is still needed for the mathematical interpretation and the written arguments.

## Releases

- [v0.2.0 · Classification and counterexample](https://github.com/Rshin2024/haefliger-thurston/releases/tag/v0.2.0) — [complete collection](https://github.com/Rshin2024/haefliger-thurston/releases/download/v0.2.0/Haefliger-Thurston-complete.zip), [primary source ZIP](https://github.com/Rshin2024/haefliger-thurston/releases/download/v0.2.0/Regularity-Theorem-Lean.zip) and [SHA-256 manifest](release-assets.sha256). The full 38-statement certificate is a separate download.
- [v0.1.0 · Original smooth project](https://github.com/Rshin2024/haefliger-thurston/releases/tag/v0.1.0) — [smooth question](proof/PlainQuestion.lean#L144-L146), [theorem](proof/HTSmooth.lean#L18), [proof and verification guide](proof/README.md), [AMS editions](manuscript/README.md) and [original checksums](releases/v0.1.0.sha256).
