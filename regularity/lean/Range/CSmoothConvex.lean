import Range.CSmoothBlend
import Range.CConvex

/-! Joint regularity under a fixed rebasing of the interpolation family. -/

noncomputable section
namespace HTRange.C

open FiniteTransport FiniteDirect Equiv
open FiniteTransport.Box.Fold (Mark clock)

variable [Regularity] {n k m : ℕ} {x : XObj n order Set.univ k}

/-- Any fixed parameter can be used for right normalization. The clock
and the position can vary together on the marked simplex. -/
theorem convex_mark_joint (hr : 2 ≤ order) (hx : Tiny x) (hj : Joint x.val.val)
    (v : Mark m k) (a : Δ k) :
    Joint (fun t : Δ m =>
      convex hr hx (stdSimplex.map (Prod.fst ∘ v) t, clock v t) * (x.val.val a)⁻¹) := by
  change LocalJoint order (fun (t : Δ m) (y : E n) =>
    convex hr hx (stdSimplex.map (Prod.fst ∘ v) t, clock v t) ((x.val.val a)⁻¹ y))
  simp only [convex_apply]
  exact prism_formula_joint hj v (x.val.val a).symm (x.val.regular.back a)

end HTRange.C
