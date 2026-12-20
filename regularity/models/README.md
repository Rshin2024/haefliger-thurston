# Equivalent models of the framed classifying space

The [main statement](../lean/Uniform/Question.lean) records composites as well as consecutive arrows and uses the full linear group. The two comparisons below change these choices separately. They preserve the resulting statements on homotopy groups, including the first nonzero degree at finite orders.

The [standalone question](Consecutive-arrows/Bare/Question.lean) imports only Mathlib. Its [answer](Consecutive-arrows/Bare/Answer.lean) includes a map of the ordinary four-sphere into the $C^2$ fiber in codimension two with no extension over the closed unit ball.

## Consecutive arrows

The [independent formulation](Consecutive-arrows/README.md) gives the face rules directly on composable strings. It proves existence and uniqueness of the normal map and a homeomorphism on path fibers. [The exact degree theorem](Consecutive-arrows/Bare/Exact.lean) includes every positive codimension and every finite integer order at least two.

The [record of the cold verification](Consecutive-arrows/evidence/record.json) includes a fresh replay and two comparisons against nine independently stated goals. Each comparison rejects three controls, including two which keep all nine statements unchanged and alter their underlying definitions. The changed files are recorded in the evidence directory as plain text. The proof does not import the challenge declarations.

## Orthogonal matrices

The [orthogonal comparison](Orthogonal/README.md) uses the full real orthogonal matrix group and fat realization. It identifies the homotopy type of the path fiber and transfers the connectivity tests, ranks and singular homology. See [the public statements](Orthogonal/Ortho/Main.lean) and the [fresh kernel log](Orthogonal/logs/rebuild.log).

## Rebuilding

Both proofs use the primary source distribution `Regularity-Theorem-Lean.zip`, available separately. They refer to that project as the primary project or t1. Build it once with the pinned compiler and library versions, retaining the object directory. Each supplement's README gives the commands to compile and verify it against those objects.

Run `shasum -a 256 -c SHA256SUMS` from the root for file integrity. This checks the distributed bytes without invoking a theorem prover.
