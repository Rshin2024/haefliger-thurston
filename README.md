# Differentiability and the homotopy of framed Haefliger spaces

[Full article, 310 pages](manuscript/regularity/Haefliger-Thurston.pdf) · [LaTeX source](manuscript/regularity/Haefliger-Thurston.tex) · [Short overview](manuscript/regularity/All-orders.pdf) · [All papers](manuscript/README.md)

**Abstract.** The Haefliger–Thurston conjecture asks whether the framed classifying space of smooth germs in codimension $n$ is $2n$-connected. The manuscript proves the smooth bound and determines its dependence on differentiability. In codimension two, every map from the four-sphere to the smooth framed space extends over the five-ball. At order two the fourth homotopy group has rational rank continuum.

Theorems A–C appear on pages 1–3. The [historical discussion](#novelty-and-open-problems) relates each statement to the original questions. The [offline reader](https://github.com/Rshin2024/haefliger-thurston/raw/refs/heads/main/regularity/Proof-guide.html) includes the articles, their sources, a degree calculator and the searchable Lean project.

## Full classification

Let $\Gamma_n^r$ be the étale groupoid of germs of local $C^r$ diffeomorphisms of $\mathbb R^n$. Differentiation at the source defines the normal map. Write

$$
F_n^r = \operatorname{hofib}\left(B\Gamma_n^r \xrightarrow{BD} B\mathrm{GL}_n(\mathbb R)\right).
$$

The linear group carries its usual topology. We take the homotopy fiber over the object vertex and use the fat realizations of both nerves. The order $r$ is a positive integer or $\infty$, where $\infty$ denotes smooth differentiability.

**Theorem A (Connectivity).** For every $n\ge 1$,

$$
F_n^r \text{ is } 2n\text{-connected}
\quad\Longleftrightarrow\quad
n=1 \quad\text{or}\quad r=1 \quad\text{or}\quad r=\infty.
$$

The bound includes degree $2n$ and holds at [every basepoint](regularity/lean/Result/Main.lean#L38). Equivalently, every continuous map $S^i\to F_n^r$ with $0\le i\le 2n$ [extends over the ball](regularity/lean/Result/Main.lean#L47) with its prescribed boundary values. The [pointwise criterion](regularity/lean/Result/Main.lean#L14) gives the same list of pairs.

At order one the fiber is weakly contractible. In [codimension zero](regularity/lean/Result/Models.lean#L13) it is contractible at every allowed order. Fractional Hölder orders, real analytic germs and the topological category are outside this formulation.

## Counterexample in the plane

Take $n=r=2$. The space $F_2^2$ is three-connected, and at every basepoint $x$,

$$
\dim_{\mathbb Q}\left(\pi_4(F_2^2,x)\otimes_{\mathbb Z}\mathbb Q\right)=2^{\aleph_0}.
$$

This disproves the finite-order prediction at its endpoint $4=2n$. The [standalone Lean statement](regularity/models/Consecutive-arrows/Bare/Answer.lean#L43-L61) expresses the failure directly as a map on the unit sphere in $\mathbb R^5$ that has no extension to its closed unit ball. The existence proof is nonconstructive.

The proof starts with small commuting diffeomorphisms $f,g$ with disjoint moved sets. The difference $[f\mid g]-[g\mid f]$ is a cycle in the discrete bar complex. Oscillating test functions detect an obstruction to bounded fillings of sequences of these cycles. A Baire category argument then produces individual cycles admitting no finite filling. Two interpolating triangles lift each such cycle to the compactly supported family complex. The geometric comparison shifts degree two to degree four.

The [plane paper](manuscript/regularity/Counterexample-C2.pdf) gives the argument in 11 pages. The [nonvanishing and rank statements](regularity/models/Consecutive-arrows/Bare/Answer.lean#L28-L42) distinguish the two conclusions. The [small certificate](https://github.com/Rshin2024/haefliger-thurston/releases/download/v0.2.0/Counterexample-C2-certificate.zip) checks nonvanishing.

## Exact first nonzero degree

**Theorem B (First nonzero degree).** Let $n\ge1$ and let $r\ge2$ be a finite integer. Set

$$
k(n,r)=n+\max\left\lbrace 2,\left\lceil\frac{n}{r-1}\right\rceil\right\rbrace.
$$

The space $F_n^r$ is exactly $(k-1)$-connected for $k=k(n,r)$. At degree $k$ the homotopy group has cardinality, integral rank and rational rank $2^{\aleph_0}$. It contains a free abelian subgroup of this rank. The first positive integral singular homology group occurs in the same degree and has the same rank.

| Codimension $n$ | Cutoff $2n$ | First degree at $C^2$ | At $C^3$ | At $C^4$ |
| ---: | ---: | ---: | ---: | ---: |
| 1 | 2 | 3 | 3 | 3 |
| 2 | 4 | 4 | 4 | 4 |
| 3 | 6 | 6 | 5 | 5 |
| 4 | 8 | 8 | 6 | 6 |
| 5 | 10 | 10 | 8 | 7 |

In codimension one the first nonzero group occurs in degree three, beyond the conjectured cutoff. For $n\ge2$, equality $k=2n$ holds precisely when $n=2$ or $r=2$. The first obstructed spheres cannot be lifted from the smooth fiber even up to free homotopy. They extend after forgetting to $C^1$, and at every lower integer order whose first nonzero degree is strictly larger.

The [first-degree paper](manuscript/regularity/First-degree.pdf) contains the proof. Its formal statements cover the [first nonzero degree](regularity/lean/Result/Exact.lean#L16), [rank and free subgroup](regularity/lean/Result/Exact.lean#L31), [singular homology](regularity/lean/Result/Exact.lean#L53) and [change of regularity](regularity/lean/Result/Exact.lean#L111).

## The critical order

**Theorem C (Perfectness).** For $n\ge1$, the identity component of the group of compactly supported $C^{n+1}$ diffeomorphisms of $\mathbb R^n$ is perfect and simple. The group of paths from the identity modulo homotopy relative to endpoints is perfect. Each path or homotopy has a common compact support.

The [commutator argument](manuscript/regularity/Critical-order.pdf) supplies the vanishing in local degree one at the order $r=n+1$.

## Novelty and open problems

For both smooth and $C^2$ germs of the plane, [Mather’s Theorem 2](https://www.mathunion.org/fileadmin/ICM/Proceedings/ICM1974.2/ICM1974.2.ocr.pdf#page=43) guaranteed vanishing through degree three. The first undecided extension in the plane was therefore $S^4\to F_2^r$ over $D^5$. Theorem A separates the smooth and finite orders in precisely this degree.

### Two formulations of Haefliger–Thurston

[Thurston (1974), p. 306](https://doi.org/10.1090/S0002-9904-1974-13475-0) formulated the smooth conjecture in terms of the first nonzero local homology group. [Haefliger’s Varenna lectures](https://doi.org/10.1007/978-3-642-11102-0_3) give the cohomological background. [Meigniez, Question 9.1 in the Nariman–Yazdi problem list](https://arxiv.org/pdf/2503.18274v2#page=31) traces the question to 1972 and singles out the extension from $S^4$ to $D^5$. The [smooth theorem](proof/HTSmooth.lean#L18-L30) establishes vanishing through $2n$ in every codimension and [gives that extension](proof/HTSmooth.lean#L44-L48).

[Hurder’s Conjecture 4.4](https://arxiv.org/pdf/0804.1240#page=11) and [Nariman’s Conjecture 2.1](https://arxiv.org/html/2401.04047v2#S2) state the broader prediction. The [plane counterexample](regularity/models/Consecutive-arrows/Bare/Answer.lean#L28-L61) gives a fourth homotopy group of rational rank continuum at $C^2$, exactly at the proposed cutoff. The [classification](regularity/lean/Result/Main.lean#L38-L45) shows that the bound fails for every $n\ge2$ and every finite integer $r\ge2$. In [Nariman (2024)](https://doi.org/10.1112/S0010437X24007498), Conjecture 1.1 is the differentiable question. Theorem 1.2 proves four-connectivity in the separate piecewise-linear category.

### Perfectness at the critical order

[Chang, Kim and Koberda, Question 6.15](https://arxiv.org/pdf/1904.08793#page=46) ask whether the group of compactly supported $C^2$ diffeomorphisms of the line is perfect. Theorem C answers this question affirmatively. The [factorization theorem](regularity/lean/Gap/Main.lean#L31-L48) writes every such diffeomorphism as a finite product of commutators in the same group.

In *Commutators of diffeomorphisms* [I (1974)](https://doi.org/10.1007/BF02566746) and [II (1975)](https://doi.org/10.1007/BF02565731), Mather treated the noncritical orders. The line at order two is the first instance of the missing case $r=n+1$. The [critical-order theorem](regularity/lean/Gap/Perfect.lean#L35-L49) proves perfectness and simplicity in every positive dimension for the group of $C^{n+1}$ diffeomorphisms of $\mathbb R^n$ joined to the identity by an isotopy with a common compact support.

### Further results and known cases

**First degree and rank.** Mather’s theorem gave $(n+1)$-connectivity for $r\ne n+1$. The [critical-order argument](regularity/lean/Result/Critical.lean#L12-L22) covers the exception, including the line at order two. For $n\ge1$ and finite $r\ge2$, the [exact calculation](regularity/lean/Result/Exact.lean#L16-L68) gives the first nonzero degree and proves that both the homotopy group and the integral homology group there have rank continuum.

**Degrees of the obstructions.** [McMillan, Corollary 6.3](https://arxiv.org/pdf/2511.09053v2#page=22) constructs smooth Godbillon–Vey examples in degree $2n+1$, beyond the proposed range. Here cycles of commuting diffeomorphisms detect classes *inside* the range for $n\ge2$ and finite $r\ge2$. The [strict vanishing theorem](regularity/lean/Range/Theorem.lean#L23-L40) and the [degree-one argument](regularity/lean/Gap/Perfect.lean#L25-L33) rule out earlier obstructions.

**Change of regularity.** The [lifting result](regularity/lean/Result/Exact.lean#L111-L130) distinguishes classes even between adjacent finite orders. In codimension five, for example, there are continuum many distinct homotopy classes of maps $S^7\to F_5^4$ that become nullhomotopic in $F_5^3$. None lifts from the smooth fiber, even up to free homotopy.

**Order one.** [Tsuboi (1989)](https://annals.math.princeton.edu/1989/130-2/p01) established weak contractibility at $C^1$. The [order-one proof](regularity/lean/FirstOrder/Classification.lean#L33-L45) formalizes that theorem within the common framework.

## Reading the proofs

The [full article](manuscript/regularity/Haefliger-Thurston.pdf) begins with the three main theorems. Part I gives the counterexample on page 6. Parts VII and VIII give the smooth argument, starting on pages 105 and 255. Section 75 on page 288 combines the cases. Appendix B, beginning on page 297, relates the proofs to the formal statements.

The [manuscript index](manuscript/README.md) lists all 13 articles and notes with their LaTeX sources. The [section concordance](manuscript/regularity/README.md) gives the corresponding sections and opening pages in the full paper.

| Construction | Paper or formal statement |
| --- | --- |
| Germ topology, the derivative and the framing path | [Standalone question with only Mathlib imports](regularity/models/Consecutive-arrows/Bare/Question.lean) |
| Comparison of ordinary strings with the main model | [Face rules](regularity/models/Consecutive-arrows/Bare/Faces.lean) and [homeomorphism of fibers](regularity/models/Consecutive-arrows/Bare/Derivative.lean) |
| The orthogonal normal classifier $BO(n)$ | [Comparison of the two fibers](regularity/models/Orthogonal/README.md) |
| The lower bound and the critical case $r=n+1$ | [Strict vanishing](manuscript/regularity/Sharp-range.pdf) and [critical order](manuscript/regularity/Critical-order.pdf) |
| Higher-dimensional cycles and the $C^1$ case | [Finite differentiability](manuscript/regularity/Finite-regularity.pdf) |
| The smooth theorem | [Smooth manuscript](manuscript/Smooth-HT.pdf), [short geometric proof](manuscript/Direct-geometric-proof.pdf) and [reading map](proof/Reading-map.md) |

## Verification

The arguments, exposition and Lean 4 formalization were developed with AI assistance. The [primary Lean project](regularity/lean/) contains 5,481 modules. Both this project and the [Lean 4.37.1 port](https://github.com/Rshin2024/haefliger-thurston/releases/download/v0.2.0/RegularityTheorem-Lean-4.37.1.zip) passed clean builds and fresh kernel replays. Two comparison programs accepted all 38 separately compiled statements and rejected each of five deliberate changes. The reported foundational axioms are `propext`, `Classical.choice` and `Quot.sound`.

From a fresh clone, check the distributed files and recorded evidence with Python 3.9 or later.

```sh
python3 -B regularity/check.py
```

For a new proof replay, unpack the [full certificate](https://github.com/Rshin2024/haefliger-thurston/releases/download/v0.2.0/Regularity-Theorem-certificate.zip) and run the following in its directory with a full Lean 4.37.1 installation. A Mathlib checkout is unnecessary for this replay.

```sh
CHECKERS="$(elan run leanprover/lean4:v4.37.1 lean --print-prefix)"
python3 -X utf8 -B check.py --sysroot "$CHECKERS" --jobs 3 --full
```

See the [verification guide](regularity/README.md), [recorded comparisons](regularity/lean/evidence/independent/results.json) and [review notes](regularity/REVIEW.md). Appendix B specifies which conclusions are formalized and which deductions use additional geometric results.

## Releases

The current papers are the journal editions linked above. The versioned archives preserve the original pagination, source distributions and checksums.

- [v0.2.0 · Classification and counterexample](https://github.com/Rshin2024/haefliger-thurston/releases/tag/v0.2.0) — [complete collection](https://github.com/Rshin2024/haefliger-thurston/releases/download/v0.2.0/Haefliger-Thurston-complete.zip), [primary source ZIP](https://github.com/Rshin2024/haefliger-thurston/releases/download/v0.2.0/Regularity-Theorem-Lean.zip) and [SHA-256 manifest](release-assets.sha256). The full 38-statement certificate is a separate download.
- [v0.1.0 · Original smooth project](https://github.com/Rshin2024/haefliger-thurston/releases/tag/v0.1.0) — [smooth question](proof/PlainQuestion.lean#L144-L146), [theorem](proof/HTSmooth.lean#L18), [proof and verification guide](proof/README.md), [current editions](manuscript/README.md) and [original checksums](releases/v0.1.0.sha256).
