# Sections of the smooth proof and their Lean declarations

This guide follows the numbering of [The smooth Haefliger–Thurston conjecture](Smooth-HT.pdf). The [offline source browser](Proof-guide.html) follows dependencies between declarations. The links below refer to the Lean files in this directory.

| Argument | Smooth paper | [Full article](../manuscript/regularity/Haefliger-Thurston.pdf) |
| --- | --- | --- |
| Framed germs and the integral statement | §1 | §45 |
| Integral filling through degree $n$ | §§2–19 | §§46–63 |
| Geometric passage to connectivity | §§20–29 | §§64–73 |
| Foliations on open manifolds | §30 | §74 |

The [shorter geometric paper](Direct-geometric-proof.pdf) assumes the integral filling theorem. For the calculation itself, the proof begins in §2 of the smooth paper. Both arguments use the free spatial cube.

## §1. The framed space and the two conclusions

A point of $F_n$ records a point of $B\Gamma_n^\infty$, the classifying space of germs of smooth local diffeomorphisms of $\mathbb R^n$, and a path from its derivative image to the vertex of $B\mathrm{GL}_n(\mathbb R)$. The path records the framing. Sections 23–28 describe how a change of coordinates moves that path.

Start with [PlainHaefliger.Question](PlainQuestion.lean#L144) and [DirectQuestion.Extension](DirectQuestion.lean#L22). The first asks for $2n$-connectivity for $n\ge 0$. In Lean, `Subsingleton` says any two elements agree. Applied to $\pi_0$ here it says the pointed space has one path component. In positive degree it says the group is trivial. The second statement asks, for $n>0$ and $0\le i\le 2n$, for an extension of each $S^i\to F_n$ over the closed ball with the original boundary values.

For the topology, follow [same](PlainQuestion.lean#L35) from equality on a neighborhood to [GermNerve](PlainQuestion.lean#L70), whose strings record arrows for every ordered pair of vertices. The relation [Face](PlainQuestion.lean#L108) deletes zero weights. This is fat realization, so even an identity edge survives. The map [normal](PlainQuestion.lean#L117) differentiates the arrows, and [Framed](PlainQuestion.lean#L127) gives the path-space fiber. The proof uses invertible linear maps with their inverses recorded explicitly. The reverse arrows already determine those inverses in [LinearNerve](PlainQuestion.lean#L78), giving the comparison [fiberHomeo](PlainCompareRealize.lean#L88).

**A short route through the proof.** Open [step_direct](DirectCore.lean#L19). Read the hypotheses above `:=` and then the two lines below it. In degree $2\le p\le 2n$, given vanishing in all lower degrees, [Above.kill](Above.lean#L16) combines three geometric inputs.

| Input | What the geometer needs | Where to read |
| --- | --- | --- |
| [Box.cube](BoxCycle.lean#L47) | Integral fillings through degree $2n$ for germs on the free cube | §§20–22 |
| [Front.thick_family](FrameThick.lean#L56) | A sphere map represented up to free homotopy by a family with a spatial variable | §§23–25 |
| [Thick.transport](FrameTrackFaces.lean#L56) | One transport germ that restricts consistently on all sphere faces | §25 |

The last argument, `fun t => t.transport`, supplies the third input for each thickening. §§26–27 start the induction in degrees zero and one. §28 explains why the three inputs then suffice.

## The finite integral calculation

**Theorem 1.2 (Integral filling).** A transport simplex assigns a diffeomorphism $T_{ab}$ of $\mathbb R^n$ to each pair of parameters $a,b$ in the standard simplex. The transport laws give $T_{ab}=g_b g_a^{-1}$ after choosing a reference vertex. Changing that vertex multiplies the whole family $g$ on the right by a constant. The goal is to fill each finite integral cycle of such families on $\mathbb R^n$ in degrees $1\le p\le n$, with a common compact support bound for each simplex.

The most direct statement is [`SmoothTransport.Statement`](TransportStatement.lean#L46). Read [`Valid`](TransportStatement.lean#L27) for support and smooth extension at the corners, then [`boundary`](TransportStatement.lean#L40) for the face signs. Here $p$ is Lean's `k+1`. [`SmoothTransport.exactness`](TransportExact.lean#L33) gives the finite-chain form. The connectivity proof uses the simplicial form [`SmoothTransport.vanishing`](TransportHomology.lean#L71), obtained from [`plot_vanishing`](SmoothPlotVanishing.lean#L30). Both draw on [`Finish.ordinary_all`](FinishInduction.lean#L25).

## Structure of the integral argument

| Question | Sections | Argument |
| --- | --- | --- |
| Where does the dimension bound enter? | §2, then §§7 and 15 | Count the remaining coordinate columns in the algebra. Later count the translation directions still available after marking a diagram. |
| How does approximation give exact equations? | §4, then §§8, 12 and 13 | Follow a pair of nearby bar simplices into a new complex and track the sign of the chain relating successive stages. |
| Why is the final filling finite? | §§18–19, then §§14–17 | Identify the class of the initial cycle. The cancellation uses finite additivity on families, even when the diagram has infinitely many levels. |

Each Lean link points to a declaration in the source directory. Names sometimes omit enclosing namespaces. In Lean, `Subsingleton` applied to a homology group says that every class equals zero. A statement of the form `Cycles ≤ Boundaries` expresses the same vanishing before taking the quotient. The last part of this guide follows dependencies in the opposite direction, from [`PlainHaefliger.solution`](HTSmooth.lean#L18) back to the calculations.

## Finite-order identities

### §2. A vanishing calculation over the Weyl algebra

For Proposition 2.2, start at [`Pinned.Universal.exact`](HigherRealUniversal.lean#L55). The proof singles out the first copy of the coordinates, so `Fintype.card J` counts $p-1$ other copies. Thus the strict inequality in Lean includes $i+p=n$. Here $p$ counts coefficient slots and $i$ is Chevalley–Eilenberg (CE) degree.

[`Koszul.Perturbation.reduce`](KoszulReduction.lean#L66) removes the translation variables up to a boundary. A class surviving the reduction would force a trace character by [`Rank.Weyl.force`](RankTrace.lean#L80). After choosing a surviving minor of size $r$, there are at most $p-1-r+i$ polynomial columns in $n-r$ remaining dimensions. Follow [`Rank.Weyl.exact_of_polynomials`](HigherRealRank.lean#L112) back to [`Interpolation.currents_of_vectors`](InterpBlocks.lean#L53), the interpolation argument of Lemma 2.1. It produces an operator that kills the representative modulo the discarded coordinates but fixes its nonzero class in the character quotient.

### §3. A controlled contraction of vector-field chains

Theorem 3.1 uses one contraction for many coefficient algebras. In [`Pinned.Universal.horizontal_exists`](HigherRealFreeRows.lean#L88) the choice of the table `F` precedes specialization to a coefficient system. Cutting off the inserted polynomial vector fields produces error terms. Each contains one factor supported in the inner ball and another supported outside a larger concentric ball. [`WeightedCE.rough_correct`](WeightedCEWindowLadder.lean#L90) corrects these errors, and [`WeightedCE.weighted_support_induction`](WeightedCEWindowLadder.lean#L108) performs the induction over chain degree.

Read [`WeightedCE.Grading.Window`](WeightedCEWindowOps.lean#L19) beside Corollary 3.2. Its field `maps` controls the lowest output exponent. Its field `desc` says that truncating the input first has no effect after the corresponding output cutoff. The source and target intervals in this identity have equal width. This is how [`WeightedJets.contract`](HigherRealJetChart.lean#L79) can be used at many precisions. The companion statement [`WeightedJets.compare`](HigherRealJetChart.lean#L84) displays both numerical tests of the corollary.

### §4. Integral bar identities to arbitrary finite order

Truncating the positive powers of $T$ makes the Lie algebras nilpotent. Their Baker–Campbell–Hausdorff products are finite. For Lemma 4.1, compare [`WeightedCE.Kills`](WeightedCEBandComplex.lean#L113) with [`IntegralBar.Kills`](HigherRealBarComparison.lean#L63). Both ask whether every cycle becomes a boundary under a specified map. [`RationalCE.rational_fill`](HigherRealRatComparison.lean#L25) reduces a given cycle to finite-dimensional Lie algebras. In the target one must include the vectors occurring in CE fillings of the images of source cycles. After clearing denominators, [`IntegralBar.divide`](HigherRealBarDivision.lean#L17) uses the uniqueness of roots of order $m$ in the target group to pass from $\partial w=mz$ to an integral filling of $z$. The two arguments meet in [`RationalCE.integral_kills`](HigherRealRatIntegral.lean#L63).

In Proposition 4.2, [`IntegralBar.Tower.templates`](HigherRealBarTower.lean#L94) chooses one filling of the universal obstruction in each degree. The obstruction $\sigma_k-\delta_kP_{k-1}$ is closed in the old group. It bounds after projection to the next group. This order lets one choose a single list before evaluating the inputs. For Lemma 4.4, check [`Evaluation.reverse_bch`](EvaluationBCH.lean#L101) against the convention $gh=g\circ h$. The flow is generated by $-X$, and pullback reverses multiplication. On actual diffeomorphisms, the formal identity gives pairs of opposite signs whose entries agree to the chosen finite order. Section 8 uses those pairs.

### §5. Small commutators without derivative loss

Read the quantifiers in the companion formulation [`Factor.Concrete.small_commutators`](FactorRealSobolev.lean#L25) of Lemma 5.1. For each small $\delta$, the first entries of the commutators are fixed before the target $Y$. A single choice of the remaining entries works in every eligible Sobolev order $r$. Their bound uses the same order $r$ of $Y$, with cost $\delta^{-8}$.

[`Factor.leading_gap`](FactorLeading.lean#L98) gives the contraction factor $1-3\delta$ for the leading term. [`Jets.smooth_fixed_point`](FactorFixed.lean#L125) constructs one smooth solution. [`Jets.homogeneous_small_commutators`](FactorConclusion.lean#L32) gives the word identity, and [`Concrete.euclidean_estimate`](FactorRealConclusion.lean#L63) supplies the estimate used in the degree-one argument.

### §6. Uniform finite-order formulas on the torus

A partition of unity introduces derivatives in a vector-field bracket. For Proposition 6.1, [`WeightedAtlas.joined_localized`](WeightedCEWindowTorus.lean#L28) localizes the corrected cycle $v-H\partial v$. [`WeightedAtlas.torus_additive`](WeightedCEWindowTorus.lean#L101) supplies the truncation identity behind Corollary 6.2. In [`TorusJets.universal_templates`](HigherRealTorusTemplates.lean#L101), the schedule fixes the input exponent $D$ **before** the accuracy $N$ is specified.

Compare [`Covered.earlier`](HigherRealTorusReadMatch.lean#L76) with [`TorusCalc.verified`](HigherRealTorusOffer.lean#L23). The first compares formal substitution with the earlier template evaluated on actual faces. The second gathers the estimates for all the finite tests at time $t=\sigma^2$. This comparison accounts for smoothing the input and the face separately.

## Retaining the exact chain identities

### §7. A one-step differential graded resolution

In Proposition 7.1 each generator of degree $q$ carries a space spanned by at most $q$ frequencies. Its annihilator gives translations that commute with the corresponding maps. Read `Matrix` as a family of generator differentials with finite rows, and `Col` as chains with those labels.

[`Coords.kernel_equation`](WallCentralKernel.lean#L26) keeps a correction in the kernel of projection. [`Tuples.transfer_bound`](WallTransferBound.lean#L21) controls the passage from formal to actual tuples using sections on vertices. [`Mark.assemble_equation`](WallFullContraction.lean#L33) gives the augmented identity $dh+hd=1-o\epsilon$. The factor $m$ in [`StageData.signed_h`](WallRealRate.lean#L54) is the number of input occurrences. It records linear growth in that number.

### §8. Refinement of a finite differential graded module

A difference of close simplices can still contain large transformations. Proposition 8.1 moves those transformations into the module and leaves a cycle whose normalized vertices are close to the identity at the finer scale. The comparison map $\phi$ goes from the new module to the old one.

Read [`Bridge.H_contract`](BridgeLocalContraction.lean#L18) for the local cone contraction, [`Acyclic.descend`](BridgeRepair.lean#L55) for the drop in old generator degree, and [`Extension.chain`](BridgeExtension.lean#L46) for the chain map. In [`Net.lift_cycle`](PairedCycle.lean#L66) the outputs `raised` and `link` are $w'$ and $h$. Passing to `classes` imposes constant right translations and gives $\phi w'-w=d_Eh$.

### §9. Fourier approximation in the presence of earlier actions

For Lemma 9.1, follow a single frequency through a change of coordinates. [`Lift.pushed_coefficient`](PrefixPhaseMode.lean#L73) identifies the Jacobian and derivative in the amplitude. [`Lift.mode`](PrefixPhaseEstimate.lean#L38) estimates the coefficient at a separated frequency. In [`Phase.Lift.transport`](PrefixTransport.lean#L72) the condition $d>s+n$ allows summation of the tail through order $s$.

For conjugation in §10, [`Torus.transport`](PrefixCubeTransport.lean#L63) uses a sharp cube projection at order zero. Its factor $\sqrt n$ converts a cube radius to a Euclidean frequency bound. The manuscript also gives a smooth multiplier formulation.

### §10. A fixed nominal Fourier radius for a finite calculation

In Lemma 10.1, $H$ fixes the formal algebra. The smaller radius $h$ determines where strong coefficient bounds begin. [`Graded.uniform_product`](PrefixGradedUniform.lean#L72) treats products, and [`Graded.Taylor.uniform`](PrefixTaylorResult.lean#L109) chooses a canonical representative using only the actual map, precision, scale and $H$. The effective radius becomes $\min(H,Nh)$. In these declarations `n+2` denotes the precision $N$.

[`Passage.represents`](PrefixConjugationResult.lean#L48) treats conjugation by an earlier diffeomorphism. [`Mix.Word.first`](FourierMixDouble.lean#L70) uses accuracy $t^{2N}$ to recover a first derivative estimate at the original scale.

### §11. Word estimates with older transformations

The number of letters in an earlier transformation can grow throughout the construction. [`Tower.first_product`](FourierTowerProduct.lean#L58) bounds the first derivative using a sum over the letters. For the higher orders needed in the tower, [`Tower.finite_sum_cost`](FourierTowerBlocks.lean#L57) divides the word into blocks with a bounded derivative sum. This gives a length-independent bound at each fixed order.

[`Age.budget`](FourierAgeBudget.lean#L31) counts the letters introduced at each earlier stage. [`Motion.high_actor`](FourierTowerActors.lean#L64) combines those counts with the decay at each stage. This gives the bound needed for iteration. Lemma 11.1 also quantifies the growth in the Sobolev norm.

### §12. Iterating the refinement

Theorem 12.1 relates cycles $z_i$ in successive modules. Each coefficient tuple has exponentially small diameter in the stage parameter $T_i$. The number of terms is bounded by $\exp(o(T_i))$. [`Seed.complete`](FourierSeedComplete.lean#L20) orders the choices for one starting cycle. [`Seed.arrays`](FourierSeedResult.lean#L32) gives a common tail for a rapidly decreasing family. [`Tower.adaptive_bootstrap`](BootstrapLimit.lean#L138) explains why each fixed derivative order eventually becomes available.

Keep the sign in [`Diagram.Step.link`](DiagramRun.lean#L37) in view. The stored link $b$ has $\partial b=\phi_i z_{i+1}-z_i$ modulo right translations. The manuscript takes $b_i=-b$, giving

$$
\partial b_i=z_i-\phi_i z_{i+1}.
$$

### §13. Lifting a tower to smooth plots

A plot here is a smooth family of diffeomorphisms over a simplex. Affine interpolation of vertex maps need not respect composition, so Proposition 13.1 first treats families of self-maps. [`Style.homotopy`](DiagramSplit.lean#L28) compares a family with interpolation of its vertices. [`Balanced.relative`](DiagramRelative.lean#L31) terminates the successive corrections by decreasing generator degree. In [`Diagram.lift_link`](DiagramLiftLink.lean#L37) evaluation gives the negative of the input link, accounting for the sign in §12.

[`Gauge.verify`](FourierGaugeDiagram.lean#L35) gives the required regularity and estimates for the families used. [`Diagram.telescope`](TelescopeActual.lean#L31) proves the boundary identity at each fixed time index once the truncation has passed it. The remaining task is to extract a conclusion in ordinary integral homology.

## Returning to compact supports

### §14. Placing families of cycles in small supports

The induction also handles arrays of cycles whose maps tend rapidly to the identity and whose supports shrink in specified directions. In Proposition 14.1, [`Assembly.Packing.value`](AssemblyPacking.lean#L130) assigns a class to a family of cycles after arranging disjoint supports. [`Rows.simultaneous_natural`](PlaceRelabelCanonical.lean#L31) controls changes of addresses. [`Comparison.directions`](ThinCompareDirections.lean#L44) compares two allowed narrow directions before placement, with no uniform angle bound between them.

Lemma 14.2 controls the auxiliary positions used later. Read [`Cube.family`](PathsCubeFamily.lean#L61) for the uniform incidence bound and [`Cube.polynomial`](PathsCubePolynomial.lean#L68) for polynomial bounds on the total number of terms and the largest position.

### §15. Cutting a torus diagram and separating its lifts

For Lemma 15.1, compare plots $k$ and $l$ near a cut by asking whether $k_s k_t^{-1}=l_s l_t^{-1}$ there for all $s,t$. Two plots can have the same nontrivial motion there. [`Same.destination`](FourierGraphMarks.lean#L58) follows the protected collar through a change of coordinates, and [`Cut.Division.transfer`](CutWindow.lean#L58) lifts a filling through one cut coordinate.

[`Sheets.resolve`](SheetResolve.lean#L60) gives the sheet resolution of Lemma 15.2. [`Good.unwrap`](FourierGraphColorUnwrap.lean#L35) pastes the lifted maps across the seams. In [`View.execute`](FourierVerticalRetained.lean#L69), track the change of cuts and the final right normalization together. They determine the deck translation in a product.

The dimension count reappears in [`Launch.frame_data`](PathsLaunchStage.lean#L73). After a degree-one correction, the height $h$ counting generator, time, cut and sheet degrees is at most $p-1$. The frequency conditions and reserved coordinates remove at most $h$ directions. The remaining translation space has dimension at least $n-h\ge1$.

### §16. The vertical relative comparison in the lifted diagram

The vertical differential acts on the plot while keeping the horizontal label fixed. For Proposition 16.1, first work on the tail of the family, then restore the finite exceptions. Compare [`Tail.Discrete.inclusion_bijective`](TailResults.lean#L84) with [`FiniteSlot.fragment_span`](FiniteSlotResult.lean#L48). The latter uses one subdivision on the integral span of a finite list.

[`Stage.compare_relative`](FullSlotStage.lean#L49) identifies the homology from an allowed strip with the relative group through degree $p$. [`Stage.common_projected`](FullSlotIntersection.lean#L57) is the two-direction comparison used in degree $p$. [`Stage.selected_zero`](FullSlotStage.lean#L55) gives the stronger vanishing through degree $p$ when a selected axis is present.

### §17. From triangular matrices to paths

A nonidentity arrow strictly lowers height, so a path of such arrows has length at most $p-1$. In [`Alphabet.chain_map`](PathsComparison.lean#L123), internal boundaries cancel against compositions of adjacent arrows. The correction for the last face uses the marking at its source.

[`Prism.Plan.chain`](AssemblySubdivision.lean#L108) checks incidence under subdivision of a change of frame. [`Frame.Flag.compatible`](AssemblyFlag.lean#L95) bounds the spread of the compression levels in a subdivided list. [`Offer.reverse`](FourierVerticalFormula.lean#L71) shows why evaluating the inverse uses only the bounded ratio of frames. Translation symmetry absorbs the large inverse compression.

### §18. Assembly of the marked filling

[`Guide.positioned`](PathsGuideResult.lean#L92) assigns positions while preserving the initial boundary. [`Scale.total_square`](DevelopmentSquare.lean#L33) checks that the enlarged differential squares to zero. For a two-step composition both routes must be developed using the cuts at their common destination.

The decisive reduction is [`Layout.two_rows`](PathsCollapseResult.lean#L24). After removing higher rows, the boundary in horizontal degree zero is a vertical boundary plus the image of a vertical cycle in row one. [`Edge.signed_invariance`](ReceiptEdgeSum.lean#L45) compares the placed classes at the ends of an edge. [`Scale.initial_zero`](ValuePlacement.lean#L44) uses finitely many matchings. Each marked subfamily has vanishing class. On every other part, the signed multiplicities add to zero. Finite additivity suffices.

### §19. Conclusion of the induction

[`Finish.euclidean`](FinishEuclidean.lean#L47) identifies the class of the single initial slot after undoing the compression. For families, [`Array.initial_recover`](PathsThinValue.lean#L62) recovers the restriction of the original class to the tail. [`Prior.complete`](PathsThinInduction.lean#L29) then uses ordinary vanishing in the current degree to restore the finite complement.

Read [`Finish.through`](FinishInduction.lean#L22) beside [`Array.induction`](PathsThinInduction.lean#L39). For $p>1$ the ordinary step uses both induction statements in strictly lower degrees. The simultaneous step completes degree $p$. Once the original class vanishes in the ordinary complex, the definition of a boundary supplies a finite primitive.

Concretely, let $c$ be the original finite cycle and $c_0$ its straightened representative. The finite changes of representative give $\partial r=c_0-c$. If $\partial u=c_0$, then $u-r$ fills $c$. The infinite diagram enters through the vanishing of the class of $c_0$. All three chains $r,u,u-r$ belong to the ordinary finite-chain complex.

## §20. From transverse plaques to global transport

A local first integral $\phi_s$ gives the motion $\phi_t^{-1}\phi_s$ between nearby parameter fibers. [Plaque.Here](PlaqueField.lean#L12) compares two such formulas near $(a,a,x)$. Read `∀ᶠ` with `𝓝` as “throughout some neighborhood.” A [Plaque.Field](PlaqueField.lean#L18) records compatible local formulas with horizontal germs outside a common ball. [glue_on](PlaqueGluing.lean#L18) chooses one representative along a compact diagonal.

The local transport law is $T_{tu}T_{st}=T_{su}$. The key quantifier in [local_uniform](PlaqueUniform.lean#L117) is the single radius that works for **every spatial input**. This permits substitution of a transported point into the next triangle identity. Replace a segment by its two halves. The four small triangles in [Triangle.double](PlaqueDyadic.lean#L36) double the radius of the law. Iteration covers the simplex. [global_transport](PlaqueGlobal.lean#L43) gives existence and uniqueness with the support and smoothness conditions of [SmoothTransport.Valid](TransportStatement.lean#L27). Uniqueness makes restriction commute with the construction.

## §21. Fragmentation at a spatial level

On a rectangle $K$, [Box.Valid](BoxData.lean#L27) requires local charts along $K$ and horizontality at the marked sides. Spatial neighborhoods extend beyond the sides. A level is [Box.Blank](BoxData.lean#L69) when the germ is horizontal along the entire spatial slice. In [Box.fragment](Fold.lean#L34), the order of the quantifiers matters. After adding a boundary to a $p$-cycle, **each summand has some blank level**. The levels may differ.

1. Pull back a first integral by $(s,x)\mapsto(P(s,x),x)$. The spatial derivative stays invertible for small $\Vert D_xP\Vert$ by [ready_radius](FoldOpen.lean#L60) and [Graph.exists_pull](FoldPull.lean#L85). Rapid variation in $s$ is allowed.
2. Apply different smooth staircases to partial sums of barycentric coordinates near disjoint spatial levels. Each staircase stays close to the identity, which keeps the spatial derivative of the interpolation small. Inserting a zero repeats a partial sum, so [Stair.twist_insert](FoldSimplex.lean#L101) gives matching faces. With more than $2(p+1)$ choices, [Stair.locally_constant](FoldSimplex.lean#L118) leaves at least one staircase constant near any given parameter.
3. Use one family of choices on the finite chain in [exists_movie](FoldMovie.lean#L76). The signed prism [Movie.boundary](StripPrism.lean#L79) preserves the class, and [Affine.subdivide](StripMesh.lean#L53) makes every piece small enough for one choice to work throughout it.

For a slab marked at just one end of the cutting direction, [Slab.end_acyclic](FoldEnd.lean#L70) compresses toward that end while fixing a neighborhood of every mark. The final pullback is horizontal. This gives filling in every positive degree.

## §22. From marked rectangles to the free cube

[Strip.Acyclic](StripBasic.lean#L77) means every integral cycle in degrees $1$ through $N$ bounds. The index `p+1` excludes degree zero. Chains are finite sums, with degeneracies retained. For the fully marked case the proof uses [SmoothTransport.vanishing](TransportHomology.lean#L71) from the compact-support calculation in §§2–19, via [transports_fill](BoxCompact.lean#L30). A chart from $\mathbb R^n$ onto the open rectangle takes compact support to horizontality near all sides. [Window.retract](BoxCompact.lean#L73) recovers the original marked germ after the round trip, so [Window.acyclic](BoxCompact.lean#L83) transfers the bound $n$.

Fix one free direction. The subcomplex of germs blank at one chosen level is a product of two slab complexes, each with a free end. The inverse to restriction splices the germs where both are horizontal, as in [Divides.surj](BoxSplit.lean#L104). Two or more cuts also leave middle slabs with both ends marked. [Acyclic.prod](StripProduct.lean#L52) handles pieces sharing the same simplex parameter.

Why can the middle slabs have a bound one degree lower? For a $p$-cycle written $u+v$ in two subobjects, the obstruction to filling separately is $\partial u=-\partial v$ in their intersection. It has degree $p-1$. For $p=1$ it is already zero because there is only one vertex. [Part.mayer](StripMayer.lean#L48) proves the finite union argument, and [Slab.step](BoxSlabFill.lean#L81) applies it to the finitely many levels chosen in §21. With $j$ free directions, [walls_fill](BoxWalls.lean#L73) gives $n+j$. In dimension two the successive bounds are $2,3,4$.

## §23. Finite framed atlases from cuts

Think of a weighted string as a partition of $[0,1]$. A cut strictly inside an interval selects a vertex, even if some zero weights are deleted. [ReadCut.isOpen_live](ReadCutBasic.lean#L115) gives open domains for these choices. Compactness of the parameter space supplies a finite subcover.

The path in $B\mathrm{GL}_n$ still matters. [lift_paths](LiftFrameLift.lean#L45) starts with the unit frame at its terminal vertex and transports frames back over the family. Appending the identity matrix gives a cone path for each framed string. The identity edge at the terminal vertex is a loop $e$ with $ee\simeq e$, hence null by [unitLoop_null](LiftFrameUnit.lean#L65). [can_frame_over](LiftFrame.lean#L57) replaces the paths by cones while keeping the germ map fixed. Interpolating the weights of the original and selected lists gives [Geometric.extract](ReadCut.lean#L14), a **free homotopy** to a finite atlas for any compact metric source.

## §24. Moving a framed atlas

How can a continuous atlas give smooth local formulas? At a chosen anchor $a$, take fixed local representatives $g_i$ of the arrows from $a$ to $i$. Put $A_i^0=w_i M_i^{-1}$ for weights $w_i$ and frames $M_i$. Use the weighted coordinate $b=\sum_i A_i g_i(y)$, so the new parameter is $(A,b)$. The derivative in $y$ of $\sum_i A_i^0g_i(y)$ at the anchor equals $M_a^{-1}$ by the frame law and $\sum_i w_i=1$. Thus [Patch.neighborhood](FramePatchExist.lean#L37) inverts the weighted coordinate locally. [Fits.slope_eq](FramePatchInitial.lean#L82) recovers the original frame by differentiation.

The coefficients $A_i$ must stay zero where their labels are unavailable. [Fits.agree](FramePatchOverlap.lean#L86) compares inverse formulas on those subspaces, and [Registry.radius](FrameTolerance.lean#L45) gives a uniform tolerance. [Motion.slides](FrameMotion.lean#L100) realizes an admissible motion as a homotopy. The next two constructions use this freedom in different ways.

## §25. Thickening a spherical family

Write $\Sigma_p=\partial\Delta^{p+1}$ and $Q=[-1,1]^n$. Use [ambient_parameters](FrameApprox.lean#L17) to approximate the central parameter smoothly. Add $cz$ to the $b$ coordinate for $z\in Q$, with one small $c>0$ for the whole family. The resulting charts $h_i(x,z)$ recover the new atlas at $z=0$. They have invertible spatial derivative and satisfy $D_z h_i(x,0)B=M_i(x)$ for $B=c^{-1}I$. [Sheet.overlap](FrameSheetRead.lean#L68) compares these charts on open spatial neighborhoods, including at the cube boundary. This yields [Front.thick_family](FrameThick.lean#L56) in arbitrary sphere dimension.

Solve $h_i(y,T(x,y,z))=h_i(x,z)$ near each diagonal point. [Thick.glue](FrameTrackGlue.lean#L18) gives one representative on the sphere before [Thick.transport](FrameTrackFaces.lean#L56) restricts it to the faces. Every double face now occurs twice with opposite signs in [Transport.label_cycle](AboveThick.lean#L88).

## §26. Contraction below the codimension

For $p<n$, [SmoothLift.exists_lift](FastLift.lean#L102) encodes a partition of unity with $p+1$ colors in a proper $p$-plane. The extra spatial direction permits successive polar coordinate changes. [Fast.exists_map](Fast.lean#L74) produces a map $\Phi$ with small values on that plane and large derivative there in **every ambient direction**. Using $(D\Phi)^{-1}$ as a frame makes the derivative error small in [SmoothLift.adjust](FastAdjust.lean#L48). The new vertex can be joined to all the old ones and contracted by [EndData.contract](FrameTerminal.lean#L96), giving [Front.contract](FrameDirect.lean#L71) and then [Front.through_lower](FrameDirect.lean#L80). This covers path connectedness for $n>0$ and the fundamental group for $n\ge 2$.

## §27. Paths of germs in rank one

An arrow can move continuously by sliding its source along a fixed local diffeomorphism. [LineArc.splice](LineArcStep.lean#L139) arranges agreement of germs where the formula changes. [rank_one_arrows](LineArrows.lean#L79) joins each arrow to the identity or to the reflection at zero.

The two frame signs enter [RankOne.coherent](RankOneSolution.lean#L45). It assigns paths $P_v$ from one reference point to the framed vertices so that $P_v e\simeq P_w$ for each framed edge $e$ from $v$ to $w$. Choosing a positive-weight vertex locally gives compatible path classes for an entire atlas. Tracking them around a loop in [loops_of_guided](RankOneLoops.lean#L78) gives [rank_one_loop](RankOne.lean#L13).

## §28. From spatial fillings to homotopy

Let $2\le p\le 2n$. A map $f:\Sigma_p\to F_n$ gives an ordinary singular cycle $c(f)$ by taking the alternating sum of its faces. Thickening also gives a spatial cycle $c_T$. The filling from §22 lives in the spatial complex. The central issue is how to read it back in $F_n$.

**Read small simplices.** Fix a transport representative $R$ on one simplex of the filling. On a small affine simplex with vertices $s_i$, put $u=\sum_i t_i s_i$ and $L_i(z)=R(u,s_i,z)$. Use the points $L_i(0)$ with weights $t_i$, frames $D L_i(0)B$ and arrows given by the germs of $L_j L_i^{-1}$. This gives a singular simplex in $F_n$.

The germs of the individual $L_i$ at zero can fail to vary continuously. To see why the arrows are continuous, take a fixed local diffeomorphism $g$ satisfying $gL_i=L_j$ near zero. Moving $u$ to nearby $u'$ precomposes both formulas with $R(u',u,-)$, whose value at zero stays near zero. The same $g$ therefore works at the moving source. See [Compatible.ratio_cont](AboveCompatible.lean#L56).

Keep the original transport representative throughout each subdivision. [read_agree](AboveRead.lean#L67) compares representatives on sufficiently small faces. Write $J_N$ for the signed sum of readings after $N$ subdivisions. For a fixed finite filling $b$ with $\partial b=c_T$, [Reader.commutes](AboveChains.lean#L58) gives $\partial J_N b=J_N c_T$ for all sufficiently large subdivision depths $N$. Read `∀ᶠ q in atTop` here as “for all sufficiently large $q$.”

**Compare the two cycles.** Interpolate between the sampled charts and the original atlas in a prism. [invisible_transfer](AboveBridge.lean#L46) and [Transport.invisible](AboveEnds.lean#L54) express the outcome as [Invisible](AboveDetect.lean#L21). Every cocycle with values in any abelian group evaluates to zero on $c(f)$. To recover the paper's statement that $c(f)$ bounds, take coefficients in $C_p(F_n)/\partial C_{p+1}(F_n)$ and send each singular simplex to its class in that quotient. This is itself a cocycle.

**Detect a based class.** Assuming all lower groups vanish, [Prism.neat](HurStraight.lean#L67) straightens simplices compatibly on faces. In degree $p$, the resulting based class defines a cocycle with values in $\pi_p(F_n)$. The proof uses additivity in [value_sum](AboveValue.lean#L127) and the alternating signs in [zero_boundary](AboveSign.lean#L53). Put a chosen based simplex on face zero of $\Sigma_p$ and constants on the other faces. The cocycle of [reading_cocycle](AboveDetect.lean#L35) evaluates to the chosen class on this cycle by [reading_based](AboveDetect.lean#L30), so [Above.detect](AboveDetect.lean#L41) forces the class to vanish. This is where the proof uses $p\ge2$.

## §29. Conclusion of the connectivity proof

[direct_from_one](DirectCore.lean#L25) applies the step in increasing degree. [HaefligerThurston.smooth](DirectAnswer.lean#L18) supplies the degree-one case according to the rank. For $n=0$, the derivative gives a homeomorphism of the two fat realizations, as shown by [normalHomeo](PlainCompareZero.lean#L44). Retaining the terminal part of a path joins each point of its fiber to the basepoint in [Zero.path](PlainCompareZero.lean#L65).

The two conclusions in §1 now follow along separate routes.

- [PlainHaefliger.answer](PlainCompare.lean#L44) combines the zero-rank case with the comparison of pointed fibers. [PlainHaefliger.solution](HTSmooth.lean#L18) applies it to the positive-rank theorem. Path connectedness lets one change the basepoint.
- For $n>0$, [Direct.rim_null](DirectSpheres.lean#L24) converts based vanishing to free nullhomotopy on simplex boundaries. [UpTo.fills](DirectSpheres.lean#L40) extends over round balls, giving [DirectQuestion.extend](DirectAnswer.lean#L36). For $n=2$ and $i=4$ the extension is a map on $D^5$ whose restriction is the given map on $S^4$.

The discussion of the first excluded degree at the end of §29 uses additional nonvanishing results. The connectivity and extension arguments above end before that discussion.

## §30. Foliations on open manifolds and further results

These results can be checked separately. The primary proof uses none of the optional modules.

| Manuscript topic | What to inspect |
| --- | --- |
| §1 and §23, variant conventions | [Consecutive arrows](supplement/GermStrings.lean), [orthogonal target](supplement/OrthoBarAnswer.lean), [positive determinant](orientation/PlusGerm.lean#L37) and [deformation relative to the positive subspace](orientation/PlusGermFinal.lean#L33) |
| §29, relative CW pairs | [Existence of an extension](supplement/HTPairs.lean#L97) through dimension $2n+1$ and [uniqueness up to relative homotopy](supplement/HTPairs.lean#L109) through $2n$ |
| §29, normal-bundle map | [Relative lifting](supplement/DerivativeAnswer.lean#L31), [ordinary lifting up to homotopy](supplement/DerivativeAnswer.lean#L36), and [the homotopy groups of the derivative](supplement/DerivativeGroups.lean) |
| §29, prescribed smooth germ | The paper supplies a geometric argument retaining the original submersions near the boundary. This step is outside the formalized extension of continuous maps. |
| §29, first excluded degree | [DirectRange](supplement/DirectRange.lean) separates the degree calculation from the external input of nonvanishing. |
| §30, open manifolds | This is a written application using classical classification and obstruction theory. |
| Frame changes | [HTApplications](supplement/HTApplications.lean) proves nullity for rotation groups through rank five. The [orbit note](Frame-orbits.pdf) treats rank six by an additional written argument. |

## Paths through the proof bodies

Read each arrow as “the body on the left refers directly to the declaration on the right.” Every arrow below is a single `valueEdges` entry in [the compressed graph](direct-audit/verified/graph.tsv.gz), described in the [audit guide](direct-audit/README.md). A line that starts at a previously listed declaration continues from that point. These are selected paths. The section guide also links companion statements that present the same mathematics in other forms.

<details>
<summary>From connectivity to the two induction steps · §19</summary>

- **The spatial cube.** [`PlainHaefliger.solution`](HTSmooth.lean#L18) → [`smooth`](DirectAnswer.lean#L18) → [`direct_from_one`](DirectCore.lean#L25) → [`step_direct`](DirectCore.lean#L19) → [`Box.cube`](BoxCycle.lean#L47)
- **Compact support.** [`Box.cube`](BoxCycle.lean#L47) → [`Box.last`](BoxCycle.lean#L41) → [`Window.acyclic`](BoxCompact.lean#L83) → [`Box.transports_fill`](BoxCompact.lean#L30) → [`SmoothTransport.vanishing`](TransportHomology.lean#L71)
- **Plots and the induction.** [`SmoothTransport.vanishing`](TransportHomology.lean#L71) → [`plot_vanishing`](SmoothPlotVanishing.lean#L30) → [`smooth_plot_homology`](SmoothPlotVanishing.lean#L21) → [`Finish.ordinary_all`](FinishInduction.lean#L25) → [`Finish.through`](FinishInduction.lean#L22)
- **The ordinary step.** [`Finish.through`](FinishInduction.lean#L22) → [`Finish.ordinary_step`](FinishOrdinary.lean#L34) → [`Finish.euclidean`](FinishEuclidean.lean#L47)
- **The simultaneous step.** [`Finish.through`](FinishInduction.lean#L22) → [`Finish.tail_step`](FinishInduction.lean#L10) → [`Finish.thin`](FinishThin.lean#L26) → [`Finish.tail_zero`](FinishZero.lean#L46) → [`Array.initial_recover`](PathsThinValue.lean#L62)

</details>

<details>
<summary>The base case and the start of the tower · §§5 and 12</summary>

- **Degree one.** [`Finish.through`](FinishInduction.lean#L22) → [`Array.both`](PathsThinInduction.lean#L49) → [`Array.induction`](PathsThinInduction.lean#L39) → [`Array.start`](PathsThinPrior.lean#L40) → [`Array.first`](PathsThinPrior.lean#L32) → [`AffinePlot.homology_one`](AffinePlotHomologyOne.lean#L13)
- **The finite complement.** [`Array.induction`](PathsThinInduction.lean#L39) → [`Prior.advance`](PathsThinInduction.lean#L35) → [`Prior.complete`](PathsThinInduction.lean#L29)
- **The commutator estimate.** [`AffinePlot.homology_one`](AffinePlotHomologyOne.lean#L13) → [`AffinePlot.degree_one`](AffinePlotOne.lean#L99) → [`AffinePlot.edge_zero`](AffinePlotOne.lean#L91) → [`AffinePlot.class₁_small`](AffinePlotLocalOne.lean#L45) → [`Concrete.splitting`](FactorRealTransport.lean#L119) → [`Concrete.factors`](FactorRealTransport.lean#L99) → [`Concrete.euclidean_estimate`](FactorRealConclusion.lean#L63)
- **The initial cycle.** [`Finish.euclidean`](FinishEuclidean.lean#L47) → [`Root.ordinary_reduction`](FourierRootOrdinary.lean#L47) → [`Root.ordinary_input`](FourierRootOrdinary.lean#L23) → [`Paths.ordinary`](PathsOfferStart.lean#L73) → [`Sheets.Adjust.ordinary`](AdjustOrdinary.lean#L50) → [`Light.universal`](FourierLightResult.lean#L48)
- **The tower for one input.** [`Light.universal`](FourierLightResult.lean#L48) → [`Seed.complete`](FourierSeedComplete.lean#L20)

</details>

<details>
<summary>From the torus to the polynomial calculation · §§2–4 and 6</summary>

- **Actual face estimates.** [`Seed.complete`](FourierSeedComplete.lean#L20) → [`TorusCalc.readout`](HigherRealTorusOffer.lean#L55) → [`TorusCalc.offer`](HigherRealTorusOffer.lean#L41) → [`TorusCalc.verified`](HigherRealTorusOffer.lean#L23) → [`TorusCalc.test_earlier`](HigherRealTorusTests.lean#L65) → [`Covered.earlier`](HigherRealTorusReadMatch.lean#L76)
- **The universal list.** [`Seed.complete`](FourierSeedComplete.lean#L20) → [`Seed.automatic`](FourierSeedTower.lean#L43) → [`TorusJets.universal_templates`](HigherRealTorusTemplates.lean#L101)
- **Integral comparison.** [`TorusJets.universal_templates`](HigherRealTorusTemplates.lean#L101) → [`Schedule.templates`](HigherRealTorusTemplates.lean#L87) → [`Schedule.kills`](HigherRealTorusTemplates.lean#L77) → [`Later.kills`](HigherRealTorusStage.lean#L92) → [`RationalCE.integral_kills`](HigherRealRatIntegral.lean#L63)
- **The rational filling.** [`RationalCE.integral_kills`](HigherRealRatIntegral.lean#L63) → [`RationalCE.stage_zero`](HigherRealRatComparison.lean#L62) → [`RationalCE.stage_fill`](HigherRealRatComparison.lean#L43) → [`RationalCE.rational_fill`](HigherRealRatComparison.lean#L25)
- **Removing the denominator.** [`RationalCE.integral_kills`](HigherRealRatIntegral.lean#L63) → [`Model.primitive`](HigherRealBarTorsion.lean#L36) → [`IntegralBar.primitive`](HigherRealBarDivision.lean#L78) → [`IntegralBar.homology_torsion_free`](HigherRealBarDivision.lean#L43) → [`IntegralBar.divide`](HigherRealBarDivision.lean#L17)
- **The obstruction cycle.** [`Schedule.templates`](HigherRealTorusTemplates.lean#L87) → [`Tower.filled`](HigherRealRatTemplates.lean#L23) → [`Tower.templates`](HigherRealBarTower.lean#L94) → [`Tower.closed`](HigherRealBarTower.lean#L85)
- **Reduction to a Euclidean chart.** [`TorusJets.universal_templates`](HigherRealTorusTemplates.lean#L101) → [`TorusJets.all_used`](HigherRealTorusCap.lean#L67) → [`TorusJets.cap`](HigherRealTorusCap.lean#L39) → [`TorusJets.weighted`](HigherRealTorusAtlas.lean#L104) → [`TorusJets.chart`](HigherRealTorusAtlas.lean#L76) → [`TorusJets.in_chart`](HigherRealTorusLocal.lean#L47) → [`TorusJets.euclidean`](HigherRealTorusLocal.lean#L37)
- **Support control.** [`TorusJets.euclidean`](HigherRealTorusLocal.lean#L37) → [`WeightedJets.contract`](HigherRealJetChart.lean#L79) → [`WeightedCE.scalar_contraction`](HigherRealWeighted.lean#L131) → [`WeightedCE.weighted_support_induction`](WeightedCEWindowLadder.lean#L108)
- **The horizontal contraction.** [`WeightedCE.scalar_contraction`](HigherRealWeighted.lean#L131) → [`Calculus.rough`](HigherRealWeighted.lean#L100) → [`PolynomialRow.rough`](HigherRealRough.lean#L88) → [`PolynomialRow.uniform_raw`](HigherRealRough.lean#L66) → [`PolynomialRow.horizontal_step`](HigherRealRough.lean#L45) → [`PolynomialRow.works`](HigherRealRough.lean#L21) → [`Universal.horizontal_exists`](HigherRealFreeRows.lean#L88)
- **The universal complex.** [`Universal.horizontal_exists`](HigherRealFreeRows.lean#L88) → [`Pinned.Universal.exact`](HigherRealUniversal.lean#L55) → [`Pinned.unpinned_exact`](HigherRealUnpinned.lean#L36) → [`Pinned.pinned_exact`](HigherRealPinned.lean#L61) → [`CE.Laws.exact`](HigherRealCETransfer.lean#L68)
- **The rank obstruction.** [`CE.Laws.exact`](HigherRealCETransfer.lean#L68) → [`Basic.Conditions.exact`](HigherRealDescent.lean#L111) → [`Conditions.exact_general`](HigherRealGeneral.lean#L88) → [`Weyl.exact_of_polynomials`](HigherRealRank.lean#L112)
- **The character forced by a nonzero class.** [`Weyl.exact_of_polynomials`](HigherRealRank.lean#L112) → [`Weyl.force`](RankTrace.lean#L80)
- **Polynomial interpolation.** [`Weyl.exact_of_polynomials`](HigherRealRank.lean#L112) → [`Polynomials.separate`](HigherRealRank.lean#L100) → [`Polynomials.kill`](HigherRealRank.lean#L92) → [`Profile.separate_currents`](HigherRealBasis.lean#L146) → [`Interpolation.currents_of_vectors`](InterpBlocks.lean#L53)

</details>

<details>
<summary>One refinement and its estimates · §§7–13</summary>

- **The simultaneous construction.** [`Finish.thin`](FinishThin.lean#L26) → [`Root.placed`](FourierRootPlaced.lean#L47) → [`Adjust.placed`](AdjustPlaced.lean#L28) → [`Adjust.to_case`](AdjustPlaced.lean#L18) → [`Case.build`](AdjustConstruct.lean#L55)
- **The transition between stages.** [`Case.build`](AdjustConstruct.lean#L55) → [`Diagram.BoundsInLimit`](TelescopeActual.lean#L23) → [`Diagram.ladder`](TelescopeRun.lean#L16) → [`Diagram.next`](DiagramRun.lean#L51) → [`Step.link`](DiagramRun.lean#L37)
- **The augmented contraction.** [`Step.link`](DiagramRun.lean#L37) → [`Plan.rows`](FourierRoundProduct.lean#L38) → [`Round.upgrade`](FourierRoundChange.lean#L42) → [`Mix.contraction`](FourierMixRows.lean#L22) → [`StageData.actualCon`](WallFullInvariant.lean#L18) → [`Mark.contract`](WallFullContraction.lean#L41) → [`Mark.assemble_equation`](WallFullContraction.lean#L33)
- **A single refinement.** [`Light.universal`](FourierLightResult.lean#L48) → [`Light.activate`](FourierLightResult.lean#L36) → [`Light.attempt`](FourierLightStart.lean#L68) → [`Light.ready`](FourierLightStart.lean#L28) → [`Pass.ready`](FourierPassSeed.lean#L58) → [`Pass.run`](FourierPassComplete.lean#L48)
- **Paired lifting.** [`Pass.run`](FourierPassComplete.lean#L48) → [`Plan.build`](FourierRoundBuild.lean#L54) → [`Plan.local_step`](FourierRoundBuild.lean#L40) → [`Plan.perform`](FourierRoundProduct.lean#L61) → [`Round.finish`](FourierRoundFinish.lean#L46) → [`Round.paired`](FourierRoundPaired.lean#L46) → [`Net.lift_cycle`](PairedCycle.lean#L66)
- **Higher orders.** [`Plan.build`](FourierRoundBuild.lean#L54) → [`Seed.build`](BootstrapConstruction.lean#L159) → [`Tower.adaptive_bootstrap`](BootstrapLimit.lean#L138)
- **A diameter estimate.** [`Pass.run`](FourierPassComplete.lean#L48) → [`Pass.presentation`](FourierPassComplete.lean#L24) → [`live.enter`](FourierRoundPlan.lean#L83) → [`Design.consume`](FourierMixDesign.lean#L34) → [`Mix.complete`](FourierMixResult.lean#L60) → [`Guard.diameter`](FourierMixDiameter.lean#L82)
- **Representing a conjugate.** [`Guard.diameter`](FourierMixDiameter.lean#L82) → [`Word.first`](FourierMixDouble.lean#L70) → [`Word.double`](FourierMixDouble.lean#L46) → [`Word.witness`](FourierMixPoint.lean#L39) → [`Moved.witness`](FourierMixWitness.lean#L55) → [`Passage.represents`](PrefixConjugationResult.lean#L48)
- **The Fourier tail.** [`Passage.represents`](PrefixConjugationResult.lean#L48) → [`Passage.total_error`](PrefixConjugation.lean#L103) → [`Passage.layer_error`](PrefixConjugation.lean#L89) → [`Torus.transport`](PrefixCubeTransport.lean#L63) → [`Lift.transport`](PrefixTransport.lean#L72)
- **The telescope.** [`Light.activate`](FourierLightResult.lean#L36) → [`Attempt.all`](FourierLightAttempts.lean#L73) → [`Diagram.telescope`](TelescopeActual.lean#L31)
- **Older transformations.** [`Attempt.all`](FourierLightAttempts.lean#L73) → [`Light.prepare`](FourierLightDisplay.lean#L66) → [`Light.rates`](FourierLightDisplay.lean#L24) → [`Light.start`](FourierLightSetup.lean#L28) → [`Light.peak`](FourierLightSetup.lean#L20) → [`Light.bounded`](FourierLightFamily.lean#L55) → [`Motion.high_actor`](FourierTowerActors.lean#L64)

</details>

<details>
<summary>Placement and cancellation · §§14–18</summary>

- **Placement.** [`Finish.euclidean`](FinishEuclidean.lean#L47) → [`Finish.bound`](FinishEuclidean.lean#L36) → [`Rows.ordinaryValue`](PlaceRelabelCanonical.lean#L20) → [`Assembly.Packing.value`](AssemblyPacking.lean#L130)
- **Sheet labels.** [`Case.build`](AdjustConstruct.lean#L55) → [`Sheets.built`](SheetScreen.lean#L29) → [`Sheets.resolve`](SheetResolve.lean#L60)
- **Positions.** [`Root.placed`](FourierRootPlaced.lean#L47) → [`Paths.tail_batch`](PathsOfferPlaced.lean#L25) → [`Output.positioned`](AdjustProduce.lean#L41) → [`Launch.positioned`](PathsLaunchResult.lean#L54) → [`Guide.positioned`](PathsGuideResult.lean#L92)
- **The space of directions.** [`Launch.positioned`](PathsLaunchResult.lean#L54) → [`Launch.frame_data`](PathsLaunchStage.lean#L73)
- **Expansion into paths.** [`Guide.positioned`](PathsGuideResult.lean#L92) → [`Alphabet.lift_filling`](PathsLift.lean#L39) → [`Levels.filling`](PathsFlag.lean#L96) → [`Alphabet.resolved_root_filling`](PathsPropagation.lean#L95) → [`Alphabet.resolved_filling`](PathsPropagation.lean#L77) → [`Alphabet.resolve_boundary`](PathsResolved.lean#L29) → [`Alphabet.chain_map`](PathsComparison.lean#L123)
- **The initial class.** [`Finish.bound`](FinishEuclidean.lean#L36) → [`Scale.root_zero`](ValueRoot.lean#L52) → [`Scale.identified_root`](ValueRoot.lean#L38) → [`Scale.identify_part`](ValueRoot.lean#L24)
- **The relative group.** [`Scale.identify_part`](ValueRoot.lean#L24) → [`Scale.insert_value`](ValueExtension.lean#L31) → [`Reindex.natural_signed`](ReindexValue.lean#L57) → [`Reindex.natural_value`](ReindexValue.lean#L44) → [`Stage.projected_comparison`](FullSlotStageNormalized.lean#L25) → [`Stage.compare_relative`](FullSlotStage.lean#L49)
- **Two directions.** [`Scale.identify_part`](ValueRoot.lean#L24) → [`Scale.initial_piece`](ValuePortion.lean#L30) → [`Root.fixed_value`](ValueIdentify.lean#L43) → [`Receipt.signed_eval`](ReceiptTop.lean#L26) → [`Receipt.evaluate`](ReceiptValue.lean#L75) → [`Receipt.independent`](ReceiptValue.lean#L57) → [`Stage.common_projected`](FullSlotIntersection.lean#L57)
- **The enlarged differential.** [`Scale.root_zero`](ValueRoot.lean#L52) → [`Scale.initialCycle`](PathsCollapsed.lean#L45) → [`Scale.initial_cycle`](PathsCollapsed.lean#L30) → [`Scale.total_square`](DevelopmentSquare.lean#L33)
- **The final two rows.** [`Scale.root_zero`](ValueRoot.lean#L52) → [`Scale.initial_zero`](ValuePlacement.lean#L44) → [`Scale.collapse_after`](PathsCollapsed.lean#L77) → [`Scale.kill_initial`](PathsCollapsed.lean#L51) → [`Layout.kill`](PathsCollapseResult.lean#L43) → [`Layout.two_rows`](PathsCollapseResult.lean#L24)

</details>
