# Comparison of placements in the order-one argument

The theorem `HTFirst.S.comparison` in [SCompare](FirstOrder/SCompare.lean) compares two positions of a packed cycle. [CEvaluate](FirstOrder/CEvaluate.lean) applies it to the finite assembly relation. The result includes $n=1$ and is independent of the degree. The two dependency reports list only `propext`, `Classical.choice` and `Quot.sound`.

The geometric construction is in [§17 of the finite differentiability paper](../../manuscript/regularity/Finite-regularity.pdf). The [packing argument](Packing.md) gives the individual arrays. [Simultaneous motions](Motions.md) supply the local changes of position.

## The comparison statement

A budget $P\ge1$ is given on the product of the row and column sets. There is a single fully occupied placement with this budget. For any two injections of a new column set, take a budget $Q$ bounded by both pulled-back budgets. If a cycle fits $Q$ and a primitive of the difference between its diagonal and its separate insertions fits $Q$ repeated on the two copies, the packed images at the injections differ by a boundary. See [CCompareData](FirstOrder/CCompareData.lean) for the precise quantifier order. The ordinary placement is defined before the two injections are chosen. The paths comparing those injections are allowed to depend on both of them.

## The geometry of the paths

The [site and track definitions](FirstOrder/SBase.lean) index a path by a slot and a natural number. Its length can vary with both the row and column. A track has disjoint support balls at all its active nodes in a row, bounded location and cofinite smallness of the largest radius above each slot. A link allows finite composition, reversal, an entire track with finitely many actor types, or a direct actor applied to two safe placements. The direct case is used when the old and new support balls overlap.

The [clock](FirstOrder/SClock.lean) chooses a positive row parameter $\delta$ tending to zero and a unit vector $e$. An integer address $q$ has center $R(q)e$ and radius multiplier $R(q)=\exp(-\delta q)$. The [initial arrangement](FirstOrder/SArrange.lean) chooses addresses ten times an injection into $\mathbb N$ and a further positive slot parameter $\varepsilon$ tending to zero.

The reserve radius is $\delta R(q)/16$, and the actual similarity ratio times $P$ is at most $\varepsilon/64$ of this radius. [SReserve](FirstOrder/SReserve.lean) proves the separation of the reserves. Restriction along any injection and decreasing the unscaled cost to $Q$ preserve these inequalities.

[SScale](FirstOrder/SScale.lean) and [SChange](FirstOrder/SChange.lean) implement an arbitrary decrease of scale inside each reserve. Two finite sweeps with ratio $1-\varepsilon$ first move towards an offset and then back to the original center, followed by a centered residual homothety of ratio in $((1-\varepsilon)^2,1]$. To compare two endpoints, [SJoin](FirstOrder/SJoin.lean) takes a common positive normalized scale below both endpoints and below the clearance allowance for the address path. At this scale [SRoute](FirstOrder/SRoute.lean) implements three phases using the existing route theorem. Each phase uses only the three allowed address increments, with a single global motion on each color, by the identity $R(q+h)=R(q)R(h)$.

## Finite homological operations for paths of arbitrary length

The value of a set of positions is an element of the chain group modulo boundaries. [SPlaces](FirstOrder/SPlaces.lean) and [SValue](FirstOrder/SValue.lean) assign a copy of the original cycle precisely at the selected active nodes, using the idle value elsewhere. Each slot has only finitely many preimages. [SAdd](FirstOrder/SAdd.lean) uses the *same* diagonal primitive for every pair of disjoint subsets, applying the two copy maps and packing its boundary. This proves finite additivity. [SMoves](FirstOrder/SMoves.lean) compares the source and destination sets of one color by the actor prism. [SEnds](FirstOrder/SEnds.lean) identifies endpoint values. A finite sum over colors cancels the shared interior by Route.telescope, including the zero-length case. Finally [SAlign](FirstOrder/SAlign.lean) identifies the restricted placement with insertion into the full placement using the smaller budget. This proves the comparison without any countable sum in homology.
