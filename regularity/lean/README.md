# The common formalization of the Haefliger–Thurston problem

Let $F_n^r$ be the homotopy fiber of the normal derivative $B\Gamma_n^r\to B\mathrm{GL}_n(\mathbb R)$. The order is a positive integer or $\infty$. For $n>0$, [Theorem A](../../manuscript/regularity/Haefliger-Thurston.pdf) states that

$$
F_n^r\text{ is }2n\text{-connected}
\quad\Longleftrightarrow\quad
n=1\quad\text{or}\quad r=1\quad\text{or}\quad r=\infty .
$$

In codimension two, the $C^2$ fiber is three-connected and the fourth homotopy group has rational rank $2^{\aleph_0}$ at every basepoint. The smooth fiber is four-connected. At order one all homotopy groups vanish in every codimension.

The paper [Nariman, Conjecture 1.1](https://doi.org/10.1112/S0010437X24007498) and the [survey, Conjecture 2.1](https://arxiv.org/html/2401.04047v2#S2) give the question. [Meigniez, Question 9.1](https://arxiv.org/pdf/2503.18274#page=31) asks for the smooth case. These references identify the problem. The proofs in this project do not assume the conjecture or results about foliations.

The formalization was developed with AI assistance. The proof of sphere nonextension is noncomputable and supplies no numerical parametrization.

## The framed space and the connectivity criterion

* [Uniform.Question](Uniform/Question.lean) defines the object with imports from Mathlib alone. A chart is a partial homeomorphism on open sets with both directions of the specified differentiability. Germs carry the quotient topology of the disjoint union of the chart domains. The normal map applies the derivative in the usual matrix topology. Both realizations are fat, and the path space has the compact-open topology.
* [Result.Main](Result/Main.lean) proves the individual-basepoint test, the all-basepoint test and the equivalent round-sphere test with boundary values fixed exactly. Degree zero tests path components. The final declaration `refutation` negates the claim with both universal quantifiers.
* [Result.Obstruction](Result/Obstruction.lean) gives the smallest example in `plane` and `plane_spheres`. [Uniform.Classification](Uniform/Classification.lean) identifies the orders which work simultaneously in every positive codimension.
* [Uniform.Forget](Uniform/Forget.lean) is the map between the actual fibers. The underlying germs, simplex weights and path of frames stay fixed. All that changes is the claimed differentiability.

Throughout, $r=\infty$ means smooth. Analytic regularity, fractional Hölder orders and the topological category at order zero are outside this derivative statement.

## Exact first degree

Theorem B fixes both the first nonzero degree and the rank there. The [finite-order paper](../../manuscript/regularity/First-degree.pdf) gives the construction of independent classes.

For $n\ge 1$ and finite integers $r\ge2$, put

$$
k=n+\max\left(2,\left\lceil\frac{n}{r-1}\right\rceil\right).
$$

[Result.Exact](Result/Exact.lean) gives the following statements in the common model. The term `(n-1)/(r-1)+1` uses natural number division.

| Declaration | Content |
| --- | --- |
| `exact_first` | Every group below $k$ vanishes and $\pi_k$ is nonzero of cardinality continuum |
| `exact_rank` | Integral rank and rational dimension are continuum. There is an injection of a free abelian group of that rank |
| `exact_homology` | Positive integral singular homology vanishes below $k$, with rank continuum at $k$ |
| `first_possible` | $\pi_{n+2}$ is nonzero exactly when $n\le 2(r-1)$ |
| `exact_through`, `exact_extensions_at` | For any upper cutoff $N$, both tests hold precisely for $N<k$ |
| `exact_spheres` | There are continuum many pairwise freely nonhomotopic maps $S^k\to F_n^r$ without disk extensions |
| `change_of_order` | When $n\ge2$, these can be chosen with no lift from smooth order even up to homotopy. After forgetting to order one they extend, as they do at any lower finite order with strictly larger first degree |

For $n=1$ the first degree is three, beyond the conjecture's cutoff. For $n\ge2$ it lies between $n+2$ and $2n$, inclusive. It equals $2n$ just when $n=2$ or $r=2$. The rank assertion does not identify the entire abelian group as free.

[Result.Models](Result/Models.lean) handles codimension zero by proving contractibility. It also gives the test on ordinary composable strings. [The model comparison](Model.md) explains the independent proof that the two presentations are homeomorphic.

## Proof map

The [critical-order factorization](../../manuscript/regularity/Critical-order.pdf) underlies the degree-one step. The [smooth paper](../../manuscript/Smooth-HT.pdf) derives connectivity from integral transport fillings.

1. The [smooth proof](HTSmooth.lean) uses integral vanishing through bar degree $n$, including the endpoint. See [SmoothPlotVanishing](SmoothPlotVanishing.lean) and [DirectAnswer](DirectAnswer.lean). The [order-one proof](FirstOrder/Classification.lean) has vanishing in every degree.
2. Write $d=r-1>0$. [Range](Range/Theorem.lean) proves the strict lower range for $pd<n$. [Gap](Gap/Main.lean) supplies the additional universal degree, including the critical case $r=n+1$. The deduction in [Result.Critical](Result/Critical.lean) is valid even when the strict estimate gives no positive bar degree.
3. [Peak](Peak/Main.lean) detects the first failure for $n\ge2d$ at $p=\lceil n/d\rceil$. [Orbit](Orbit/GResult.lean) gives another obstruction through $p=n$ for the remaining cases with $n\ge2$. These suffice for [Result.Main](Result/Main.lean).
4. For the stronger formula one needs $p=2$ throughout $n<2d$. [Pair](Pair/MTheorem.lean) produces two-dimensional cycles. [The merge](Pair/GMerge.lean) uses this construction and the higher degree calculation on their respective ranges. [Pair.Answer](Pair/Answer.lean) states the resulting finite-order theorems, including the line. In this finite presentation the order parameter in angle brackets is the predecessor.
5. [Result.Exact](Result/Exact.lean) passes along homeomorphisms to the same space used at order one and at the smooth endpoint. The proofs of the exact homotopy and singular homology statements use the respective structures on that space.

## Source provenance

The [provenance record](provenance.json) accounts for all 2,986 smooth modules, 2,452 finite modules and 43 files in the common presentation. In the finite development two namespace names change to avoid collisions with the smooth code. `HaefligerThurston` becomes `FiniteOrderTools` and `IndependentAtlas` becomes `FiniteAtlasTools`. The integrity script reverses the substitutions and checks every original digest. No axiom joins the developments.

## Rebuild

Use Lean 4.34.0-rc1 (commit `3447a668783dbce1a8fdb97101dd067687b2b418`) with the original [Mathlib revision](https://github.com/leanprover-community/mathlib4/commit/274ed6d67d9b226c557813b9ce437574cccdce11). All project dependencies are pinned in [lake-manifest.json](lake-manifest.json). From the root of this archive the following steps install or obtain the dependencies, then run the source build and a fresh kernel replay.

```sh
elan toolchain install leanprover/lean4:v4.34.0-rc1
lake exe cache get
python3 -B -X utf8 verify.py --mathlib .lake/packages/mathlib --workers 3 --objects build --fresh Result.Exact
```

With a clean, cached copy of the exact mathematical library already available, the last command alone suffices. Supply its path to `--mathlib`. Pass a new directory for `--objects`, or omit that option for a temporary build. `verify.py` does not use the network. It checks the source hashes, treats compiler warnings as errors and checks every printed axiom dependency list against `propext`, `Classical.choice` and `Quot.sound`. There are no proof objects in this archive. See the [saved rebuild log](evidence/rebuild.log) and [independent export instructions](independent/README.md).

The inventory in [sources.json](sources.json) gives the line count and SHA-256 of each input. All 5,481 modules are in the import closure of `Result.Exact`. Run `python3 -B audit_files.py` to check the files and the recorded evidence separately from a rebuild. The digest manifest [SHA256SUMS](SHA256SUMS) covers the distributed files other than itself.
