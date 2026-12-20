import Range.CMovieParam
import Range.CConvex
import Range.MX

/-! Based straightening on one prism simplex and compatibility with restriction. -/

noncomputable section
namespace HTRange.C

open FiniteTransport FiniteOrderTools Strip Equiv Critical.Shift
open Critical.Component (Plot origin)
open FiniteTransport.Box.Fold (Mark constant clock)
open scoped unitInterval

variable {n r j k m : ℕ} {x : XObj n r Set.univ k}

theorem movieTiny_pull (hx : Tiny x) (w : V j → V k) : Tiny (x.pull w) := by
  obtain ⟨R, hR⟩ := hx
  refine ⟨R, fun a b => ?_⟩
  simpa only [XObj.pull, Plot.pull, Plot.normalize, Function.comp_apply,
    mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left] using
      hR (stdSimplex.map w a) (stdSimplex.map w b)

/-- The prism keeps the same value at both copies of each vertex. -/
theorem movie_convex_vertex (hr : 2 ≤ r) (hx : Tiny x) (i : V k) (b : I) :
    convex hr hx (stdSimplex.vertex i, b) = x.val.val (stdSimplex.vertex i) := by
  apply Perm.ext
  intro y
  rw [convex_apply, movie_sum_vertex i (fun j => x.val.val (stdSimplex.vertex j) y)]
  rw [← add_smul, sub_add_cancel, one_smul]

theorem movie_convex_pull (hr : 2 ≤ r) (hx : Tiny x) (w : V j → V k)
    (hy : Tiny (x.pull w)) (t : Δ j) (b : I) :
    convex hr hy (t,b) = convex hr hx (stdSimplex.map w t,b) *
      (x.val.val (stdSimplex.map w (origin j)))⁻¹ := by
  apply Perm.ext
  intro y
  rw [convex_apply, Perm.mul_apply, convex_apply]
  rw [movie_sum_map w t (fun i => x.val.val (stdSimplex.vertex i)
    ((x.val.val (stdSimplex.map w (origin j)))⁻¹ y))]
  simp only [XObj.pull, Plot.pull, Plot.normalize, Function.comp_apply,
    stdSimplex.map_vertex, Perm.mul_apply]

/-- Normalize at the first vertex of the particular prism simplex. -/
def movieLift (hr : 2 ≤ r) (hx : Tiny x) (v : Mark m k) : XObj n r Set.univ m := by
  refine ⟨Plot.normalize _ ((convex_family hr hx).precomp (movieParam_continuous v)), ?_⟩
  obtain ⟨K,hK,hU,hs⟩ := x.property
  exact ⟨K,hK,hU,fun t => (convex_supported hr hx hs (movieParam v t)).mul
    (convex_supported hr hx hs (movieParam v (origin m))).inv⟩

theorem movieLift_val (hr : 2 ≤ r) (hx : Tiny x) (v : Mark m k) (t : Δ m) :
    (movieLift hr hx v).val.val t = convex hr hx (movieParam v t) *
      (convex hr hx (movieParam v (origin m)))⁻¹ := rfl

theorem movieLift_apply (hr : 2 ≤ r) (hx : Tiny x) (v : Mark m k) (t : Δ m) (a : E n) :
    (movieLift hr hx v).val.val t a =
      convex hr hx (stdSimplex.map (Prod.fst ∘ v) t, clock v t)
        ((x.val.val (stdSimplex.vertex (v 0).1))⁻¹ a) := by
  have he : convex hr hx (movieParam v (origin m)) =
      x.val.val (stdSimplex.vertex (v 0).1) := by
    rw [movieParam, origin, stdSimplex.map_vertex]
    exact movie_convex_vertex _ _ _ _
  rw [movieLift_val, he, Perm.mul_apply]
  rfl

theorem movieLift_supported (hr : 2 ≤ r) (hx : Tiny x) {K : Set (E n)}
    (hs : ∀ t, Supported K (x.val.val t)) (v : Mark m k) (t : Δ m) :
    Supported K ((movieLift hr hx v).val.val t) := by
  rw [movieLift_val]
  exact (convex_supported hr hx hs _).mul (convex_supported hr hx hs _).inv

theorem movieLift_pull (hr : 2 ≤ r) (hx : Tiny x) (v : Mark m k) (w : V j → V m) :
    (movieLift hr hx v).pull w = movieLift hr hx (v ∘ w) := by
  apply XObj.ext
  intro t
  change (movieLift hr hx v).val.val (stdSimplex.map w t) *
    ((movieLift hr hx v).val.val (stdSimplex.map w (origin j)))⁻¹ = _
  simp only [movieLift_val, movieParam_comp, mul_inv_rev, inv_inv, mul_assoc,
    inv_mul_cancel_left]

theorem movieLift_side (hr : 2 ≤ r) {y : XObj n r Set.univ (k+1)} (hy : Tiny y)
    (i : Fin (k+2)) (v : Mark m k) :
    movieLift hr (movieTiny_pull hy i.succAbove) v = movieLift hr hy (sideMap i ∘ v) := by
  have he (t : Δ m) :
      convex hr (movieTiny_pull hy i.succAbove) (movieParam v t) =
        convex hr hy (movieParam (sideMap i ∘ v) t) *
          (y.val.val (stdSimplex.map i.succAbove (origin k)))⁻¹ := by
    rw [movieParam_side]
    exact movie_convex_pull hr hy i.succAbove _ (movieParam v t).1 (movieParam v t).2
  apply XObj.ext
  intro t
  simp only [movieLift_val, he, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left]

end HTRange.C
