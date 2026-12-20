# Commuting tori and the first nonzero homotopy group

This note treats the boundary case $n=2(r-1)$ of [Theorem B](../../manuscript/regularity/Haefliger-Thurston.pdf). It describes the direct geometric argument in the formal proof. For the deduction by the compact-support comparison, see [the finite differentiability paper](../../manuscript/regularity/Finite-regularity.pdf), §10.

## The boundary case

Put $n=2d$, $r=d+1$ and $p=n+2$ for an integer $d\ge1$. Write $F_n^r$ for the path fiber of the derivative map $B\Gamma_n^r\to B\mathrm{GL}_n(\mathbb R)$ at the vertex. The conclusions at every basepoint $x$ are

$$
\begin{aligned}
  &F_n^r\text{ is }(p-1)\text{-connected},\\
  &\operatorname{rank}_{\mathbb Z}\pi_p(F_n^r,x)
  =\operatorname{rank}_{\mathbb Z}H_p(F_n^r;\mathbb Z)
  =|\pi_p(F_n^r,x)|=2^{\aleph_0}.
\end{aligned}
$$

In particular $\pi_p$ contains a free abelian subgroup on continuum many generators. Here $p=2r\le 2n$, so for every integer $r\ge2$ the choice $n=2r-2$ contradicts connectivity through degree $2n$. For $r=2$ the first nonzero group is $\pi_4(F_2^2)$. This family leaves the other codimensions at fixed order, and the order $r=1$, outside its scope.

The [germ topology](FiniteDirect/PlainQuestion.lean#L37) comes from the disjoint union of the domains of local $C^r$ diffeomorphisms by identifying samples at the same point that agree on a neighborhood. The [fat realizations](FiniteDirect/PlainQuestion.lean#L116) identify zero weights with face restrictions. The [path fiber](FiniteDirect/PlainQuestion.lean#L135) uses the compact-open topology on paths. Its Lean abbreviation is [Space](Family/GDirect.lean#L14). The order parameter stores $r-1$.

The order-indexed [every_order](Family/Theorem.lean#L22) gives connectivity and cardinality. The [rational rank](Family/Theorem.lean#L53) after tensoring $\pi_p$ with $\mathbb Q$ is also continuum. The universal connectivity assertion is [refuted](Family/Theorem.lean#L90) already by $d=1$.

The underlying statements are [through_succ](Family/GResult.lean#L18), [first_cardinal](Family/GResult.lean#L26), [first_rank](Family/GRank.lean#L20), [first_free](Family/GRank.lean#L24) and [first_homology_rank](Family/GRank.lean#L29). This guide follows the geometric proof, beginning with the analytic input. All chains below have finite support and integer coefficients.

## The input and its realization by triangles

Let $b$ range over binary sequences. The [independent family theorem](Family/MVerified.lean#L18) supplies pairs $f_b,g_b$ of $C^r$ diffeomorphisms of $\mathbb R^n$ supported in the closed unit ball, as small in $C^r$ as desired, with disjoint moved sets. In particular $f_bg_b=g_bf_b$. Their bar cycles

$$
\tau_b=[f_b\mid g_b]-[g_b\mid f_b]
$$

are integrally independent modulo boundaries. The precise [independence condition](Family/MManyDefs.lean#L12) quantifies over the number of terms in a proposed filling, the integer weights and a common bound on supports and on the displacements of its entries and their inverses through order $r$. Every finite bar filling admits such a bound by compactness. The [simultaneous choice](Family/MManyDense.lean#L81) uses a finite bit test separating one branch from all the others in each putative relation. This is how one obtains independence for a *single* family.

A [joint transport simplex](FiniteDirect/TransportStatement.lean#L23) sends a point over $a$ to the point over $b$ by $T_{ab}=u_bu_a^{-1}$. It obeys composition and has a common compact support bound. Its joint $C^r$ condition includes ambient extensions at faces and corners. Common right composition of all $u_a$ leaves $T$ unchanged.

Fix a pair $f,g$. Interpolate each of the lists

$$
(fg,g,1),\qquad (gf,f,1)
$$

by taking the affine combination of the images of each spatial point. For sufficiently small input the spatial derivative stays uniformly close to the identity. The [resulting triangles](Family/GSmall.lean#L22) define joint transports. Their [difference is a cycle](Family/GTorus.lean#L26). The middle faces agree by commutativity, and the remaining faces cancel in pairs by [common right composition](Family/GAffine.lean#L24).

Pass to continuous plots with spatial $C^r$ regularity. Read each triangle as $[u_0u_1^{-1}\mid u_1u_2^{-1}]$. This sends the difference to $\tau_b$. On a tetrahedron with successive ratios $a,b,c$ it sends the boundary to

$$
[b\mid c]-[ab\mid c]+[a\mid bc]-[a\mid b].
$$

The [formula for a finite chain](Family/GRead.lean#L36) would turn any bounding relation in the continuous plot complex into a forbidden bar filling. Thus the [same cycles are independent](Family/GManyCycles.lean#L48) both there and in the joint model. The degree-two homology of each has [rank continuum](Family/GResult.lean#L41) over both $\mathbb Z$ and $\mathbb Q$.

## The role of degree two

The lower-degree argument uses $r\le n$. Divide the straight path $F_t$ from the identity to a sufficiently small diffeomorphism into $M^n$ pieces. The identity

$$
F_t F_s^{-1}-\mathrm{id}=(F_t-F_s)\circ F_s^{-1}
$$

bounds each displacement in $C^r$ by $C_r\varepsilon/M^n$ when the original size is $\varepsilon$. This [estimate](FiniteDirect/EvenChunks.lean#L103) uses derivatives only through order $r$. Conjugate the pieces into disjoint balls of scale $1/(8nM)$ by fixed maps. The worst amplification of a displacement jet is $(8nM)^{r-1}$. Taking $M$ large makes the combined residual at most $\varepsilon/2$ because $r-1<n$.

The [halving argument](FiniteDirect/EvenHalving.lean#L20) and the [finite commutator word](FiniteCritical/FiniteWord.lean#L60) turn these estimates into an exact factorization. The resulting [vanishing](FiniteDirect/EvenHalving.lean#L49) of $H_1$ in the joint model gives [connectivity](FiniteDirect/EvenDirect.lean#L26) through degree $n+1$. It also supplies the lower-degree fillings needed on rectangles in the next step.

## Freeing one spatial coordinate

A [box simplex](FiniteDirect/BoxData.lean#L29) records local transport germs over a spatial rectangle. A marked face requires the transport germ to be horizontal there. A level is *blank* if that same condition holds everywhere along its slice. A [window retraction](Disproof/GWindow.lean#L16) carries the independent family from joint transports to a box with all faces marked.

Suppose $j$ coordinates have been freed. The independent cycles now have degree $h=2+j$, and the corresponding [lower filling range](FiniteDirect/BoxWalls.lean#L76) on all such rectangles extends through $h-1$. Choose another coordinate. Call the object with its two ends still marked $M$ and the object with those ends free $X$. All other markings remain fixed. Let $P_t$ be the part of $X$ blank at an interior level $t$. A single such part is acyclic in positive degrees. A finite nonempty intersection has fillings through degree $h-1$, by cutting into the end pieces and the intervening marked rectangles.

Take an $h$-cycle $z$ on $M$. Compactness and finiteness give [two levels](Disproof/GCollar.lean#L51) $a<b$ in its blank end collars. Forget the end markings to get $\bar z$. Choose primitives

$$
\partial U=\bar z=\partial V,\qquad U\in C_{h+1}(P_a),\quad V\in C_{h+1}(P_b).
$$

The new cycle is $U-V$. To see why its class retains the information in $z$, take the coefficient group

$$
T=C_h(M)/\partial C_{h+1}(M).
$$

For two levels $a<b$, clip a chain in $P_a\cap P_b$ to the intervening strip, extend horizontally outside and take its class in $T$. Extend the evaluation by zero on generators outside this intersection. Write $F_{ab}$ for the resulting linear map, with $F_{ba}=-F_{ab}$ and $F_{aa}=0$. Then $F_{ab}(\bar z)=[z]$ for the chosen collars. The evaluations kill boundaries in double intersections. On cycles in a triple intersection they satisfy

$$
F_{ac}=F_{ab}+F_{bc}.
$$

The [additivity proof](Disproof/GEvaluation.lean#L64) uses the [product splitting](Disproof/GProduct.lean#L56) in the first possible homology degree. A cycle in the product of the two adjacent marked strips is homologous to the sum of the two projection cycles placed on the coordinate axes.

### Testing a finite relation

Allow each family member to use its own levels. Suppose a finite sum $\sum_i m_i(U_i-V_i)$ bounds in $X$. By [relative fragmentation](Disproof/GRelative.lean#L59) its filler can be replaced by one supported on a finite union of $P_t$, keeping the boundary exactly. In this step a graph deformation creates the blank levels after sufficiently fine subdivision. Subtracting the prism on the boundary and making the analogous subdivision correction preserves the prescribed boundary. Both corrections preserve existing blank levels.

Include the finitely many $a_i,b_i$ among the levels in use. On these levels choose [linear maps](Disproof/GPotential.lean#L14) $A_t:C_h(X)\to T$ such that $A_a-A_b=F_{ab}$ on cycles in $P_a\cap P_b$. Here is the [gluing argument](Disproof/GGlue.lean#L149). At a new level $t$ the desired prescriptions $F_{tj}+A_j$ agree on cycles in their overlaps by triple additivity. To glue prescriptions $F,G$ on two pieces, choose a linear primitive $K$ for supported boundaries of degree $h-1$ in the overlap. One constructs $K$ inductively on generators by first correcting each generator by a primitive of its own boundary. Replace $F(c)$ by

$$
F(c-K\partial c)+G(K\partial c).
$$

This agrees with $G$ on all overlap chains while retaining $F$ on cycles. The lower filling range permits this operation over a finite union by splitting cycles across overlaps and filling the crossing boundaries there.

Evaluate any $(h+1)$-simplex $\sigma$ in the union by $L(\sigma)=A_t(\partial\sigma)$ using a level where it is blank. This is independent of the choice, since a change evaluates $F_{ab}$ on a double-intersection boundary. On a simplex of degree $h+2$ all faces share one such level, so $L$ kills its boundary. Yet $L(U_i-V_i)=[z_i]$. Thus the [proposed relation](Disproof/GManyTransgression.lean#L17) gives $\sum_i m_i[z_i]=0$ in $T$, forcing every $m_i=0$.

This proves the [one-coordinate step](Disproof/GSpread.lean#L103). [Iterating the argument](Family/GManyIterate.lean#L59) $n$ times gives independent $p$-cycles on the free cube.

## Finite singular relations

Restrict to spatial germs at the center. Any proposed relation here uses only finitely many representatives and face equalities. A single sufficiently small spatial scale works for all of them. The [scaling prism](FiniteDirect/RecoveryScale.lean#L73) then lifts the relation back to the free cube. This preserves [independence at the center](Family/GCenter.lean#L30).

The lower connectivity result gives [fillings of matched boundaries](Family/GCenter.lean#L35) through degree $p-1$ in the centered germ model. Choose [compatible cone operators](FiniteDirect/RecoveryCone.lean#L68) in that range. For each $p$-simplex $x$ write $s(x)=x-C(\partial x)$. The $p+2$ signed simplices in this expression fit together as the facets of a simplex boundary, called a shell here. For a cycle $z=\sum_x n_x x$ the [shell identity](Disproof/GShellSum.lean#L12) is

$$
\sum_x n_x s(x)=z-C(\partial z)=z.
$$

On each shell choose a finite framed atlas. Realize it in the derivative path fiber and take the singular fundamental cycle $\Phi(s)$. The essential quantifier in [classify_relations](FiniteDirect/RelationsFinal.lean#L22) is that this choice precedes *every* test relation. For any finite family and any integer weights,

$$
\sum_i a_i\Phi(s_i)=\partial w\quad\Longrightarrow\quad
  \sum_i a_i s_i=\partial w'
$$

in the respective chain complexes. Testing a single nullhomotopy would miss relations involving several shells.

To recover a relation, take all simplices of the proposed singular filling and include the labeled boundary data. Encode their face gluings by [polynomial coordinates](FiniteDirect/RelationsPolynomial.lean#L23). For a face label $\alpha$ and a point with barycentric coordinates $t$ in a simplex $\sigma$, one coordinate is

$$
\sum_{\theta^*\sigma=\alpha} \prod_j t_{\theta(j)}
$$

over increasing face inclusions $\theta$. Other coordinates multiply each summand by $t_{\theta(i)}$. At the maximum dimension with a nonzero product only the inclusion of the positive coordinates survives. Thus one [recovers the face label and the surviving weights](FiniteDirect/RelationsPolyDetect.lean#L20). This handles repeated labels and collapsed faces.

Attach collars for the separate prescribed shells to this finite space. Pull back framed data, recover local spatial germs with the prescribed outer traces and use the collar prisms to correct the resulting chain. The [chain comparison](FiniteDirect/RelationsCompare.lean#L43) gives $w'$ by adding these prisms with coefficients $a_i$ to the recovered image of $w$. Applying this to the shell decompositions gives [independent singular classes](Family/GShellRank.lean#L48) in $H_p(F_n^r;\mathbb Z)$.

## From cycles to homotopy classes

The [Hurewicz surjection](Family/MHurewicz.lean#L16) in the first possible degree supplies an additive map onto singular homology. Arbitrary lifts of an independent family along it are independent, since any relation descends. The [based comparison](Family/GRankCore.lean#L13) gives this at every point of the stated path fiber. The geometric argument uses no Mather–Thurston comparison hypothesis.

For the upper bound, a point in a fat realization has a representative with positive weights. Regard these weights as lengths of consecutive intervals. At rational points in the interiors record the left endpoints and lengths, and for each pair of such points record the arrow between their intervals. These data recover the representative. On a second-countable domain there are at most continuum choices of the open sets where these observations are defined and of the continuous real-valued data there. Germ arrows require care because their space can fail to be Hausdorff. Record their sources and use [local chart sheets](Family/GArrowCard.lean#L58) on a countable basis, sampling each representative on a countable dense subset of the model space. Applying [the map bound](Family/GSpaceUpper.lean#L163) also to the path coordinate gives $|\pi_p|\le2^{\aleph_0}$. The two ranks therefore equal continuum.

There is a second route to a statement about free homotopy classes. A [cylinder comparison](FiniteDirect/CylinderFinal.lean#L44) shows that freely homotopic realizations give homologous shells. By the shell identity, every centered cycle class is a finite sum of these shell classes. If there were fewer than continuum many free homotopy classes, [counting finite sums](Disproof/GCardinalLift.lean#L10) would give fewer than continuum many centered cycle classes. This contradicts their independence.

Omit the free homotopy class of the constant maps. One can then choose [maps from the ordinary round sphere](Family/GSpheres.lean#L122), indexed by all binary sequences, pairwise distinct up to free homotopy, each failing to extend over the closed ball. An extension would give a free nullhomotopy by radial contraction. This choice of sphere maps asserts pairwise distinction and nonextension. The free subgroup above comes from the separate argument using all integral relations. No continuity in the indexing sequence is asserted.
