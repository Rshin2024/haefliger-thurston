# Consecutive arrows and the fourth homotopy group of the plane

The presentation in [Question.lean](Bare/Question.lean) records the consecutive arrows of a simplex. It imports only Mathlib. The result in [Answer.lean](Bare/Answer.lean) includes the following counterexample to [the conjecture with arbitrary positive order](https://arxiv.org/html/2401.04047v2#S2).

**Counterexample.** For twice continuously differentiable germs in codimension two there is a continuous map from the unit sphere in $\mathbb R^5$ to the framed classifying space with no extension to the closed unit ball. This is the declaration `StandardGerms.counterexample`. See also the [plane paper](../../../manuscript/regularity/Counterexample-C2.pdf), §§6–7.

The orders in the question are extended natural numbers. The quantifier starts at one. The extra top of Mathlib's differentiability type, used for analytic regularity, is outside this range. No predecessor indexing is used here. Every instance of `BGerms 2 2` has ordinary order two and dimension two.

## Comparison with the common model

[Question](Bare/Question.lean) defines the charts, the open-sheet quotient topology on germs, and a composable string by its consecutive arrows and vertices. The linear space in degree $k$ consists of exactly $k$ invertible continuous endomorphisms with the usual group topology. The displayed rules for each face delete an end arrow or compose adjacent arrows in source-to-target order. Only faces are glued. Both quotient topologies are the actual quotient of the disjoint union of simplex products.

There are no project imports in the question. In particular it specifies the normal map through a predicate rather than by choosing a construction of its continuity. This predicate requires the map to apply the derivative to each consecutive arrow of every simplex and retain the weights.

* [Faces](Bare/Faces.lean) proves the explicit face relations are the graphs of the face maps of the audited strings. Equality of the gluing relations induces homeomorphisms of the realizations.
* [Derivative](Bare/Derivative.lean) gives existence and uniqueness. It constructs a homeomorphism between the two path fibers, including the entire path of frames. This part imports the model comparison without importing the classification.
* [Answer](Bare/Answer.lean) proves that the fiber is inhabited. The counterexample theorem includes existence of the normal map, and the homotopy group statement holds at every basepoint. The criterion with codimension zero included is $n\le1$ or $r=1$ or $r=\infty$.
* [Exact](Bare/Exact.lean) proves the first degree, cardinality, integral and rational ranks, and the sharp round-sphere extension test. In finite integer order $r\ge2$ and positive codimension $n$, the first degree is $n+\max(2,\lceil n/(r-1)\rceil)$.

This supplement reuses the main mathematical proof. It independently specifies and compares the spaces. The existence proof is noncomputable.

## Reproduce the checks

Follow the primary source README in `Regularity-Theorem-Lean.zip`, keeping the object directory `build`. From this supplement's directory, set `P` to the path of the unpacked source root. A different location for the pinned Mathlib checkout or the build may be passed directly.

```sh
P=/path/to/Regularity-Theorem-Lean
SOURCE_LEAN="$(elan run leanprover/lean4:v4.34.0-rc1 lean --print-prefix)"
python3 -X utf8 -B verify.py --project "$P" --objects "$P/build" \
  --mathlib "$P/.lake/packages/mathlib" --sysroot "$SOURCE_LEAN" \
  --out bare-run --fresh
```

The script checks the 5,481 main sources against the expected manifest, compiles each of the five supplementary modules from source with warnings treated as errors, and checks all ten dependency reports. The optional `--fresh` adds a fresh kernel replay. Use a new output directory for each run.

To compare the exports, first build the exporter and install the checkers as directed in the main project's `independent/README.md`. Then run

```sh
CHECKERS="$(elan run leanprover/lean4:v4.37.1 lean --print-prefix)"
python3 -X utf8 -B verify.py --project "$P" --objects "$P/build" \
  --mathlib "$P/.lake/packages/mathlib" --sysroot "$SOURCE_LEAN" \
  --out bare-compare --jobs 2 --checkers "$CHECKERS" \
  --exporter "$P/tools/exporter/.lake/build/bin/lean4export"
```

The [nine proposed types](challenge/Challenge.lean) compile separately from the proof, against only the standalone question and Mathlib. Both verified comparison programs must accept the original export. Three altered versions must fail.

1. Change the asserted nonzero fourth homotopy group to the third.
2. Keep the proposed assertions intact and cap the chart regularity at one in both directions.
3. Keep the assertions intact and reverse the order of matrix multiplication in the interior face of the linear nerve.

These controls test formal agreement of the definitions and types. Rejection alone makes no assertion about the truth of any modified conjecture.
