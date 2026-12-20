import Range.CSmoothConvex
import Range.CMovieX

/-! The straightening movie stays in the joint subobject on joint inputs
and lands there at time one on every input. -/

noncomputable section
namespace HTRange.C

open FiniteTransport FiniteDirect
open FiniteTransport.Box.Fold (Mark clock)

variable [Regularity] {n k m : ℕ} {x : XObj n order Set.univ k}

/-- The marked simplex is a fixed right rebasing of the joint interpolation. -/
theorem movieX_run_joint (hr : 2 ≤ order) (hx : Tiny x) (hj : Joint x.val.val)
    (v : Mark m k) :
    Joint (((movieX n order hr).run x v).val.val) := by
  have he : ((movieX n order hr).run x v).val.val =
      fun t : Δ m => convex hr hx (stdSimplex.map (Prod.fst ∘ v) t, clock v t) *
        (x.val.val (stdSimplex.vertex (v 0).1))⁻¹ := by
    funext t
    exact Equiv.ext (movieX_run_apply hr hx v t)
  rw [he]
  exact convex_mark_joint hr hx hj v _

/-- At the final endpoint the only input values used are the vertex maps. -/
theorem movieX_true_joint (hr : 2 ≤ order) (hx : Tiny x) :
    Joint (((movieX n order hr).endpoint true x).val.val) :=
  affine_joint (movieX_affine hr hx)

/-- The default plot outside the small chart is constant, so the endpoint
is joint even before imposing admissibility on the support of a chain. -/
theorem movieX_true_joint_all (hr : 2 ≤ order) (x : XObj n order Set.univ k) :
    Joint (((movieX n order hr).endpoint true x).val.val) := by
  classical
  by_cases hx : Tiny x
  · exact movieX_true_joint hr hx
  have he : (movieX n order hr).endpoint true x = xBase n order Set.univ k := by
    change (if h : Tiny x then movieLift hr h (Box.Fold.constant k true)
      else xBase n order Set.univ k) = _
    rw [dite_eq_right hx]
  rw [he]
  exact Joint.of_global (fun z : Parameters k × E n => z.2) contDiff_snd (fun _ _ => rfl)

end HTRange.C
