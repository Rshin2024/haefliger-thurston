# Relative lifting, homotopy groups and frame orbits

These statements use the compiled [smooth proof](../README.md). The primary project imports no module from this supplement. [HTApplications](HTApplications.lean) gives the geometric consequences and [HTAll](HTAll.lean) collects the checks.

The [lifting paper](../What-a-framing-remembers.pdf) explains the boundary condition on a relative CW pair. The [orbit paper](../Frame-orbits.pdf) separates the argument through rank five, which is formalized here, from the rank-six theorem.

## Statements and modules

| Module | Result |
| --- | --- |
| [DerivativeQuestion](DerivativeQuestion.lean), [DerivativeAnswer](DerivativeAnswer.lean) | Relative lifting of any normal-bundle classifying map up to homotopy through relative dimension $2n+1$. Both the prescribed map and its comparison path are retained on the base of the pair. |
| [DerivativeGroups](DerivativeGroups.lean) | The derivative induces an isomorphism on positive homotopy groups through $2n$ and a surjection in degree $2n+1$, at every basepoint. This follows directly by lifting cubes and their homotopy prisms. |
| [HTPairs](HTPairs.lean) | Pointed contraction in rank zero, sphere extension in all ranks, and extension over Hausdorff relative CW pairs through dimension $2n+1$ with uniqueness relative to the base through dimension $2n$. |
| [DirectRange](DirectRange.lean) | If integral transport cycles fill through degree d in spatial dimension n, the fiber is (n+d)-connected. The last corollary takes external nonvanishing at $2n+1$ as an explicit premise to obstruct transport filling one degree beyond the theorem. |
| [OrthoBarAll](OrthoBarAll.lean), [OrthoBarAnswer](OrthoBarAnswer.lean) | Reduction to the actual orthogonal matrix bar space, including a deformation retraction, comparison of the pointed homotopy fibers, connectivity and round sphere extension. |
| [GermStrings](GermStrings.lean) | Pointed comparison with the nerve using consecutive composable arrows only. |
| [HTApplications](HTApplications.lean) | Vanishing in the consecutive-arrow model. A relative CW homotopy theorem. All maps from the special orthogonal matrix group through rank five, including the specific inverse-frame map in rank five. The rank-six proof in [the orbit note](../Frame-orbits.pdf) is outside the machine checks. |
| [TransportQuestion](TransportQuestion.lean), [TransportAnswer](TransportAnswer.lean) | A statement on the free integral groups on valid transports, with the statement file importing only mathlib. |
| [ClassPrism](ClassPrism.lean) | A concrete three-tetrahedron filling for the worked square in [the introductory note](../From-plaques-to-transport.pdf). |

## The moving basepoint

The argument in [DerivativeMoving](DerivativeMoving.lean) handles the step from the vertex fiber to a map of a cell into the full linear bar construction. Contract the disk to its center and append a path from the center image to the vertex. On the boundary, join the given comparison path to this chosen path, and fill the result in the vertex fiber. The only remaining task is to keep the original paths on the boundary. Delete an initial segment of the joined path, continuously, until just the chosen second path is left. This supplies the prescribed side of a prism whose target is the contractible space of paths ending at the vertex. Fill the prism and read each path at time zero. This recovers the boundary paths exactly.

See [DerivativeTails](DerivativeTails.lean), [DerivativeSlide](DerivativeSlide.lean), [DerivativeCell](DerivativeCell.lean) and [DerivativePair](DerivativePair.lean). The degree statements use [DerivativeCube](DerivativeCube.lean), [DerivativeOnto](DerivativeOnto.lean) and [DerivativeInjective](DerivativeInjective.lean). The written application to plane fields on closed manifolds additionally uses classical regularization outside these checks.

## Verification

Retain a clean build in a new directory named `build` as in [the primary instructions](../README.md). From the project root, with the same choice of mathlib and toolchain, run

```sh
lake exe cache get $(cat supplement/mathlib-modules.txt)
python3 -X utf8 -B supplement/verify.py --mathlib .lake/packages/mathlib \
  --primary build --workers 2 --fresh HTAll
```

The verifier checks the set of primary object filenames and their modification times. Keep the primary build used for verification. The recorded [supplemental build](audit.txt) has 71 additional modules and 278 axiom queries covering 272 distinct declarations. Neither the one-goal plain-text certificate nor the two-goal direct proof audit includes these supplementary declarations.
