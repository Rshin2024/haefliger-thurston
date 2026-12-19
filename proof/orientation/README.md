# The orientation-preserving convention

The main result deals with all smooth germ arrows. Here we restrict the germ arrows and the linear arrows simultaneously to positive determinant and take the corresponding homotopy fiber. The forgetful map realizes the oriented fiber as a closed subspace of the original one. It is a strong deformation retract in every rank.

- [The oriented spaces](PlusGermData.lean) use the positive subspaces in each degree with their own fat realizations. [The linear model](PlusGermGL.lean) identifies the positive linear realization with the bar of the positive determinant subgroup.
- [Path signs](PlusGermPath.lean) propagate the positive terminal orientation along a path using live cuts. The [continuity argument](PlusGermContinuity.lean) uses the signs, even though the auxiliary matrix lifts were chosen one path at a time.
- [Retraction](PlusGermRetraction.lean) corrects the germ coordinates and every point on the linear path. [Closed embedding](PlusGermImage.lean) identifies the image.
- [Interleaving](PlusGermBlend.lean) transfers a negative vertex's weight to a corrected copy. On a positive vertex the copy always has weight zero. This keeps all positive configurations fixed under face-only realization, including strings of identity arrows.
- [The homotopy](PlusGermFinal.lean#L33) acts on both coordinates, matches the two initial linear endpoints and fixes the terminal vertex. [The answer](PlusGerm.lean#L37) includes all basepoints and all ranks, with [exact sphere extensions](PlusGerm.lean#L46) for positive ranks.

## Check

Use the retained primary objects and the same Lean and mathlib versions as in the [project instructions](../README.md). From the extracted project root, run

```sh
lake exe cache get $(cat orientation/mathlib-modules.txt)
python3 -X utf8 -B orientation/verify.py --mathlib .lake/packages/mathlib \
  --primary build --workers 2 --fresh PlusGermFinal
```

See the [recorded check](audit.txt) for these 20 modules and ten axiom queries. This supplement uses only the primary build and mathlib. It is outside the separate single-statement proof export and two-statement kernel audit.
