# Mathematical statement and verification of the proof

The numbering below follows the [standalone papers](../manuscript/README.md). The [section concordance](../manuscript/regularity/README.md) locates each argument in the full article.

## The framed path fiber

The shortest self-contained statement of the problem is [Bare.Question](models/Consecutive-arrows/Bare/Question.lean). Its construction has five ingredients.

1. The positive order ranges through the extended naturals. Its coercion into the differentiability type sends the infinite order to smooth differentiability, below the distinct analytic order. Both forward and inverse conditions hold on open sets.
2. The arrow space is a quotient of the disjoint union of chart domains. A single representative parametrizes a sheet by its source. No topology is imposed on the set of representatives. Agreement as germs requires equality on a neighborhood. Agreement of finite jets would give a different space.
3. Each germ simplex has consecutive composable arrows. On the linear side the arrows are units in the continuous endomorphism ring of real Euclidean space. The derivative acts in the ordinary topology. An interior face composes adjacent arrows by applying the later one last. End faces drop a single arrow. Fat realization retains degeneracies and identifies zero weights by faces.
4. The homotopy fiber consists of a point in the realization of germs and a compact-open path from its derivative image to the one object of the linear realization. There is an explicit existence and uniqueness proof for the continuous map with the prescribed simplex values. There is also a proof that this fiber is nonempty.
5. The homotopy groups are the cubical Mathlib groups, based at arbitrary points. The degree-zero type tests path components. The counterexample requires a map on the round unit sphere. Its existence is proved, and any putative extension must agree on every boundary point.

For a check that involves no homotopy group notation, inspect `StandardGerms.counterexample` in [Bare.Answer](models/Consecutive-arrows/Bare/Answer.lean). For the distinction between codimension two and the exceptional codimension one, compare `plane` in that file with `ExactFinite.line` in the primary project's `Pair/Answer.lean`.

## The main implications

| Mathematical question | Source of the argument |
| --- | --- |
| Why can the coordinate changes depend on the chosen waves? | [The plane, §3](../manuscript/regularity/Counterexample-C2.pdf#page=2). The entropy estimate is uniform before any filling is chosen. |
| Why does a sequence obstruction rule out an ordinary finite filling? | [The plane, §6](../manuscript/regularity/Counterexample-C2.pdf#page=7). A fixed cancellation pattern passes to the sequence group. The product of choices on disjoint squares avoids every bounded relation. |
| Where does the shift by codimension occur? | [First degree, §6](../manuscript/regularity/First-degree.pdf#page=26) for the classical route. The Lean argument uses finite geometric comparisons, including [RelationsFinal](lean/FiniteDirect/RelationsFinal.lean). |
| Why does the first possible degree exceed the codimension by at least two? | [Critical order, §§10–11](../manuscript/regularity/Critical-order.pdf#page=11). Quantitative commutators use fixed supports and the path argument accounts for loops. |
| Why is the ceiling exact, including equality? | [Sharp range, §10](../manuscript/regularity/Sharp-range.pdf#page=21). The lower bound is strict. The moment inequalities in §10 cover both equalities in $2d\le n\le pd$. |
| Why can two colors work on the line? | [First degree, §§4–5](../manuscript/regularity/First-degree.pdf#page=18). Both colors use the same covector window. The averaged square estimate needs $n<2d$, where $d=r-1$. |
| Why is the answer different at smooth order? | [The smooth theorem](../proof/Smooth-HT.pdf). The proof fills smooth transports through the endpoint independently of the finite-order formula. |

## Scope of the checks

The [primary](lean/) and [stable](https://github.com/Rshin2024/haefliger-thurston/releases/download/v0.2.0/RegularityTheorem-Lean-4.37.1.zip) projects each include a source rebuild, a fresh replay and separate comparisons of 38 statements with the proofs in their exported environment. The proof source does not import the challenge declarations. The proof dependency reports use only `propext`, `Classical.choice` and `Quot.sound`.

The comparison programs check an independently compiled set of target types, including their referenced definitions. They reject one change at a time in the first nonzero degree, the exceptional order, the exceptional codimension, the degree formula and a commutator product. The [consecutive-arrow check](models/Consecutive-arrows/README.md) also tests two definition changes without altering the text of its nine challenge statements.

| Question | Relevant evidence |
| --- | --- |
| Did the project build from the identified sources? | The primary project's `sources.json`, `provenance.json`, `evidence/rebuild.log` and `evidence/independent/inventory.tsv` |
| Are the theorem types the ones proposed? | The separate `independent/crosscheck.py` programs and the results for con-leche and con-ron in verified mode |
| Are the proof terms checked by additional implementations? | The reports for Nanoda, the ordinary and paranoid kernel builds, and Lean4Lean. The kernel builds share an implementation. The type comparisons and the kernel replays answer different questions. |
| What can a reviewer rerun most quickly? | The small extracted proof in [the counterexample certificate](https://github.com/Rshin2024/haefliger-thurston/releases/download/v0.2.0/Counterexample-C2-certificate.zip), using the certificate command in the [repository README](../README.md#verification) |

A digest identifies the bytes under review. It does not verify a mathematical statement or authenticate the author. An altered claim failing comparison shows a mismatch in that test. It need not show that the altered claim is mathematically false. Finally, automated checks of formal propositions leave the reader responsible for comparing the mathematical question with its formalization.
