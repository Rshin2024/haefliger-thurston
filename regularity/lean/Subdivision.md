# Subdivision, time and integral transport chains

The order-one proof of [weak contractibility](../../manuscript/regularity/Finite-regularity.pdf), §§12–18, uses a subdivision of the parameter simplex followed by a simultaneous placement. This note records the signs, degree bounds and passage from the reduced chains to the framed space.

Two complementary results connect geometry with the algebra of compact transports. The [time argument](FirstOrder/GPositioned.lean#L51) takes a reduced array cycle and produces a controlled family with one prescribed boundary. At the other end, the [geometric transfer](FirstOrder/GGeometry.lean#L31) turns integral fillings on compact transports, in all positive degrees, into weak contractibility of the derivative path fiber. Between these results one needs the argument that converts the controlled family to a finite primitive in the original array complex.

## A single subdivision depth

A row $T$ is compactly supported parallel transport over a parameter simplex. An [array](FirstOrder/Base.lean#L23) consists of rows $T_s$ indexed by $s\in I$. For each $\varepsilon>0$, all but finitely many rows satisfy the [derivative bound](FirstOrder/Base.lean#L16)

$$
\Vert D_xT_s(a,b,x)-\mathrm{id}\Vert \le\varepsilon
 \quad\text{for every }a,b,x.
$$

Measuring every pair of parameters ensures that [affine restriction](FirstOrder/GAffine.lean#L54) preserves the bound. For each exceptional row the spatial derivative is [continuous in all variables](FirstOrder/GSmall.lean#L14) by factoring transport through one vertex and applying the chain rule. It is the identity at $a=b$. On the product of the parameter pair and a support ball, uniform continuity gives [a positive mesh tolerance](FirstOrder/GSmall.lean#L37). The derivative is already the identity off that ball.

Take the minimum tolerance for the finitely many exceptions in the finitely many array labels of a chain. [Convexity](FirstOrder/GMesh.lean#L26) passes the strict diameter bound from the vertices to a whole subsimplex. Thus [one finite depth](FirstOrder/GMesh.lean#L56) suffices for every array and every row at this step. No uniform support radius across rows is required.

## The signs of the time boundary

Start from a reduced cycle $z$ in degree $p>0$ of the [model](FirstOrder/Model.lean#L8). Take its chain in degree $p$. [Successive subdivisions](FirstOrder/GSequence.lean#L18) give cycles $z_i$ and prisms $v_i$ with

$$
\partial v_i=z_i-z_{i+1}.
$$

At stage zero impose no bound. At $i>0$ require every row of each label in $z_i$ and $v_i$ to satisfy the derivative bound with $\varepsilon=2^{-i}$. The [negative subdivision prism](FirstOrder/GStep.lean#L31) retains the bound of the source because its support consists of affine restrictions. [Reduction](FirstOrder/GBudget.lean#L21) commutes with the differential and recovers $z$ at the initial stage.

Write $V_i$ for placement at time $i$ and $H_i$ for placement on the adjoining time edge. The edge adds one to the degree. Its orientation is specified by the [two differential formulas](FirstOrder/GTime.lean#L60)

$$
\partial V_i x=V_i\partial x,\qquad
 \partial H_i x=V_i x-V_{i+1}x-H_i\partial x.
$$

Thus $u_i=V_i v_i+H_i z_{i+1}$ has [boundary](FirstOrder/GTelescope.lean#L18) $V_i z_i-V_{i+1}z_{i+1}$. At each stage sum only the incoming terms within distance one. At stage zero the sum is $V_0z$, and at every positive stage it is zero. This is the entire [telescoping identity](FirstOrder/GTelescope.lean#L39).

## Multiplicities in the subdivision

Each [time label](FirstOrder/GTime.lean#L72) is one reduced simplex with its time tag. A vertex label at $i$ satisfies the size condition of stage $i$. An edge label satisfies that of $i+1$, ensuring that both endpoints meet their own tests. The [number of signed faces](FirstOrder/GFee.lean#L73) is at most $p+4$ in all the degrees in use. A [linear splitting](FirstOrder/GCodec.lean#L61) encodes each nonzero reduced generator by a singleton and each base generator by zero. Together these give the [stage structure](FirstOrder/GStage.lean#L20).

Individual cycles and prisms have [finite signed decompositions](FirstOrder/GBudget.lean#L61). Their lengths may grow arbitrarily. The [positional correction theorem](TransportCore/PathsPosLift.lean#L72) assigns lists of addresses while keeping the boundary equal to the original cycle at the single root address. The [joint cost bound](TransportCore/PathsPosJoint.lean#L32) controls the total number of visits to any one address. This gives the conclusion for arbitrary $I$. Degree zero follows directly since all vertices agree and the reduced group there vanishes.

## The passage to the framed space

For a singleton index, the array condition is automatic. [Singleton comparison](FirstOrder/MJoint.lean#L39) takes vanishing of positive-degree reduced homology to ordinary joint transport fillings. Assume such fillings through every finite degree. Each fully marked rectangle is a retract of the transport model. To free one coordinate through degree $N$, use fillings through $N-1$ on every interior subrectangle with the two ends of that coordinate marked. [Induction on the number of free coordinates](FirstOrder/GWalls.lean#L15), keeping $N$ arbitrary, yields [fillings on the free cube](FirstOrder/GWalls.lean#L42).

For a framed sphere of degree $k\ge2$, [fill its label cycle](FirstOrder/GAbove.lean#L16) in degree $k$. The geometric comparison, with vanishing of the lower homotopy groups, then [kills the sphere class](FirstOrder/GAbove.lean#L24). In the induction at the origin the low-dimensional comparison handles degree zero and, for codimension greater than one, degree one. A separate loop argument handles codimension one. Passing from the origin to every basepoint gives the result for the [plain path fiber](FirstOrder/GGeometry.lean#L31).
