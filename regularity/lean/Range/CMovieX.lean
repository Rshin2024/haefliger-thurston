import Range.CMovieLift

/-! The straightening movie on compactly supported plots. -/

noncomputable section
namespace HTRange.C

open FiniteTransport FiniteOrderTools Strip Equiv Critical.Shift
open Critical.Component (origin)
open FiniteTransport.Box.Fold (Mark clock constant)

variable {n r k m : ℕ} {x : XObj n r Set.univ k}

open scoped Classical in
private def runX (hr : 2 ≤ r) (x : XObj n r Set.univ k) (v : Mark m k) :
    XObj n r Set.univ m :=
  if hx : Tiny x then movieLift hr hx v else xBase n r Set.univ m

private theorem runX_eq (hr : 2 ≤ r) (hx : Tiny x) (v : Mark m k) :
    runX hr x v = movieLift hr hx v := by
  rw [runX, dite_eq_left hx]

def movieX (n r : ℕ) (hr : 2 ≤ r) :
    Movie (strip (X n r Set.univ)) (strip (X n r Set.univ)) where
  ok x := Tiny x
  run x v := runX hr x v
  face {k m x} hx i v := by
    change (runX hr x v).pull i.succAbove = runX hr x (v ∘ i.succAbove)
    rw [runX_eq hr hx, runX_eq hr hx]
    exact movieLift_pull hr hx v i.succAbove
  side {k m x} hx i v := by
    change runX hr (XObj.pull x i.succAbove) v = runX hr x (sideMap i ∘ v)
    rw [runX_eq hr (movieTiny_pull hx _), runX_eq hr hx]
    exact movieLift_side hr hx i v

theorem movieX_run (hr : 2 ≤ r) (hx : Tiny x) (v : Mark m k) :
    (movieX n r hr).run x v = movieLift hr hx v :=
  runX_eq hr hx v

theorem movieX_run_apply (hr : 2 ≤ r) (hx : Tiny x) (v : Mark m k) (t : Δ m) (a : E n) :
    ((movieX n r hr).run x v).val.val t a =
      convex hr hx (stdSimplex.map (Prod.fst ∘ v) t, clock v t)
        ((x.val.val (stdSimplex.vertex (v 0).1))⁻¹ a) := by
  rw [movieX_run hr hx]
  exact movieLift_apply hr hx v t a

theorem movieX_run_supported (hr : 2 ≤ r) (hx : Tiny x) {K : Set (E n)}
    (hs : ∀ t, Supported K (x.val.val t)) (v : Mark m k) (t : Δ m) :
    Supported K (((movieX n r hr).run x v).val.val t) := by
  rw [movieX_run hr hx]
  exact movieLift_supported hr hx hs v t

theorem movieX_false (hr : 2 ≤ r) (hx : Tiny x) :
    (movieX n r hr).endpoint false x = x := by
  change runX hr x (constant k false) = x
  rw [runX_eq hr hx]
  apply XObj.ext
  intro t
  rw [movieLift_val, movieParam_false, movieParam_false, convex_zero, convex_zero,
    x.val.start, inv_one, mul_one]

theorem movieX_true_apply (hr : 2 ≤ r) (hx : Tiny x) (t : Δ k) (a : E n) :
    ((movieX n r hr).endpoint true x).val.val t a =
      ∑ i : Fin (k+1), t.val i • x.val.val (stdSimplex.vertex i) a := by
  change (runX hr x (constant k true)).val.val t a = _
  rw [runX_eq hr hx, movieLift_val, movieParam_true, movieParam_true]
  have he : convex hr hx (origin k, 1) = 1 :=
    (movie_convex_vertex hr hx 0 1).trans x.val.start
  rw [he, inv_one, mul_one, convex_one_apply]

theorem movieX_true_vertex (hr : 2 ≤ r) (hx : Tiny x) (i : V k) :
    ((movieX n r hr).endpoint true x).val.val (stdSimplex.vertex i) =
      x.val.val (stdSimplex.vertex i) := by
  apply Perm.ext
  intro a
  rw [movieX_true_apply hr hx]
  exact movie_sum_vertex i (fun j => x.val.val (stdSimplex.vertex j) a)

theorem movieX_affine (hr : 2 ≤ r) (hx : Tiny x) :
    AffinePlot ((movieX n r hr).endpoint true x) := by
  intro t a
  rw [movieX_true_apply hr hx]
  simp only [movieX_true_vertex hr hx]

theorem movieX_support (hr : 2 ≤ r) (hx : Tiny x) {K : Set (E n)}
    (hs : ∀ t, Supported K (x.val.val t)) (t : Δ k) :
    Supported K (((movieX n r hr).endpoint true x).val.val t) :=
  movieX_run_supported hr hx hs (constant k true) t

end HTRange.C
