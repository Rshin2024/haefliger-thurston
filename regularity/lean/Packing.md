# Joint placement of order-one arrays

At order $r=1$, spatial rescaling leaves the bound on the first spatial derivative unchanged. This is the analytic point behind [the placement argument](../../manuscript/regularity/Finite-regularity.pdf), §§16–17. The definitions below are in [FirstOrder](FirstOrder), in the namespace `HTFirst.A`. The main imports are `FirstOrder.AChain`, `FirstOrder.ACycle` and `FirstOrder.APut`. They work for arbitrary slot types, including the empty type.

## A uniform bound for the faces of a row

[ATime](FirstOrder/ATime.lean) defines the global map `R` into the simplex. On the closed simplex its restriction `rho` squares and renormalizes each barycentric coordinate. It commutes with insertion of a zero. [AJoint](FirstOrder/AJoint.lean) cuts off both ambient parameter variables before applying `R`. The resulting displacement agrees with the retimed row on the simplex, vanishes outside a compact set, and reads an actual spatial displacement at every ambient parameter pair. Every uniform spatial derivative bound therefore remains valid.

The predicate `Fit P x` in [APlace](FirstOrder/APlace.lean) covers all pullbacks of `x` by vertex lists of length at most the original length. These lists form a finite type, so `fit_exists` obtains one bound by taking a finite upper bound. A face may have a sharper spatial bound than the original simplex. Giving each restriction its own certificate preserves this sharper bound without needing to extend its parameters inside the corresponding face of a larger simplex. `Fit.face` uses composition of the vertex lists.

## Assembly of the transports

A placement $L$ gives the center, positive scale and activity predicate for each chart. The radius of an active ball in slot $t$ of row $i$ is the product of the scale and the prescribed bound,

$$
\rho_{i,t}=\ell_{i,t}P_{i,t}.
$$

In Lean the product is `L.l i t * L.P (i,t)`. The active balls in each row are bounded and pairwise disjoint. Their radii tend to zero off finite subsets of the slots. Only active charts enter these three requirements.

[AScale](FirstOrder/AScale.lean) bounds the full derivative by the sum of the chart radius and the spatial derivative error. The spatial derivative error alone keeps its original bound. [AGlue](FirstOrder/AGlue.lean) calls [LGlue](FirstOrder/LGlue.lean) on the active subtype of each row. The derivatives converge uniformly over finite partial sums because at most one omitted chart contributes at each point. [AValid](FirstOrder/AValid.lean) proves that each conjugated transition preserves its closed chart ball, using its inverse with the parameters reversed. Joint validity of the assembled row follows. [APacked](FirstOrder/APacked.lean) projects the finite exceptional set of slots to a finite exceptional set of rows, obtaining an actual output array.

For `hf : ∀ z, Fit (L.P z) (x.val z)`, use `packed_fitted L x hf`, `packed_on L x hf i t ha a b y hy` and `packed_off L x hf i a b y hy`. The packed value is the unique array satisfying the chart equations. If no array satisfies them, the total definition uses the base array. The fitted case rules out that fallback.

## Reduced chains

* `fits_exists` and `fits_finset_exists` choose the costs of a chain or finite set of chains. `fits_mono` permits increasing costs. `fits_d` uses the same costs on the boundary.
* [AChain](FirstOrder/AChain.lean) gives `pack_d L hf`, `pack_cycle L hz hf` and `pack_boundary L hz hf`. In the last theorem the fit hypothesis applies to the chosen primitive. `pack_grade` holds unconditionally.
* [APut](FirstOrder/APut.lean) proves `pack_put L e hf` for the pullback of a placement by an injection of columns, with `hf` on the source chain. The pointwise `packed_put` holds even without this hypothesis because the two chart specifications are equivalent for every candidate output.
* [ACycle](FirstOrder/ACycle.lean) gives `root_reflect L t ha z hf hb`. The root column is active in each row. Its packed value is a rowwise similarity of the retimed array. The inverse similarity reflects boundaries, and the retiming is homologous to the identity by the prism in [ARetime](FirstOrder/ARetime.lean).
