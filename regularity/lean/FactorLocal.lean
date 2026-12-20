import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Small displacements and the commutator error

These pointwise statements use actual Fréchet derivatives. They give the
smooth inverse, the support bound, the exact precomposition by the inverse
of the opposite product, and the two quadratic Taylor remainders.
-/

noncomputable section
namespace HaefligerThurston.Factor
open Metric Set
open scoped ContDiff NNReal

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem perturbation [CompleteSpace X] [Nontrivial X] {u : X → X}
    (hu : ContDiff ℝ ∞ u) {K : ℝ≥0} (hk : K < 1) (hd : ∀ x, ‖fderiv ℝ u x‖₊ ≤ K) :
    ∃ f : X ≃ₜ X, (∀ x, f x = x + u x) ∧ ContDiff ℝ ∞ (⇑f) ∧
      ContDiff ℝ ∞ (⇑f.symm) := by
  have hdu := hu.differentiable (by simp)
  have hLip := lipschitzWith_of_nnnorm_fderiv_le hdu hd
  let g := fun x => x + u x
  let e := ContinuousLinearEquiv.refl ℝ X
  have ha : ApproximatesLinearOn g (e : X →L[ℝ] X) univ K := by
    intro x _ y _
    change ‖x + u x - (y + u y) - (x-y)‖ ≤ _
    rw [show x + u x - (y + u y) - (x-y) = u x - u y by abel]
    exact hLip.norm_sub_le _ _
  have hsmall : Subsingleton X ∨ K < ‖(e.symm : X →L[ℝ] X)‖₊⁻¹ := by
    right
    change K < ‖ContinuousLinearMap.id ℝ X‖₊⁻¹
    rwa [ContinuousLinearMap.nnnorm_id, inv_one]
  let f := ha.toHomeomorph g hsmall
  have hD (x : X) : ∃ A : X ≃L[ℝ] X, HasFDerivAt (⇑f) (A : X →L[ℝ] X) x := by
    have hn : ‖-fderiv ℝ u x‖ < 1 := by
      rw [norm_neg]
      exact (show ‖fderiv ℝ u x‖₊ < 1 from (hd x).trans_lt hk)
    have hi : IsUnit (1 + fderiv ℝ u x) := by
      simpa only [sub_neg_eq_add] using isUnit_one_sub_of_norm_lt_one hn
    refine ⟨ContinuousLinearEquiv.ofUnit hi.unit, ?_⟩
    change HasFDerivAt (⇑f) hi.unit.val x
    rw [hi.unit_spec]
    exact (hasFDerivAt_id x).add (hdu x).hasFDerivAt
  choose A hA using hD
  have hf : ContDiff ℝ ∞ (⇑f) := contDiff_id.add hu
  exact ⟨f, fun _ => rfl, hf, f.contDiff_symm hA hf⟩

/-- With the composition convention of the manuscript. -/
def commMap (f l : X ≃ₜ X) (x : X) := f (l (f.symm (l.symm x)))

omit [NormedSpace ℝ X] in
theorem comm_support (f l : X ≃ₜ X) {R t : ℝ} (ht : 0 ≤ t)
    (ha : ∀ x, ‖f x - x‖ ≤ t) (hb : ∀ x, R < ‖x‖ → l x = x)
    (x : X) (hx : R+t < ‖x‖) : commMap f l x = x := by
  have hl : l.symm x = x := by
    apply l.injective
    rw [Homeomorph.apply_symm_apply, hb x (by linarith)]
  have hy : R < ‖f.symm x‖ := by
    have h := ha (f.symm x)
    rw [Homeomorph.apply_symm_apply] at h
    linarith [norm_sub_norm_le x (f.symm x)]
  rw [commMap, hl, hb _ hy, Homeomorph.apply_symm_apply]

omit [NormedSpace ℝ X] in
theorem comm_formula (f l : X ≃ₜ X) {a b : X → X} (hf : ∀ x, f x = x + a x)
    (hl : ∀ x, l x = x + b x) (x : X) :
    let z := f.symm (l.symm x)
    commMap f l x - x = (a (z + b z) - a z) - (b (z + a z) - b z) := by
  let z := f.symm (l.symm x)
  have hx : l (f z) = x := by simp [z]
  change f (l z) - x = _
  conv => lhs; rhs; rw [← hx]
  rw [hf, hl, hl, hf]
  change _ = (a (z + b z) - a z) - (b (z + a z) - b z)
  abel

theorem taylor_shift {a : X → X} {K : ℝ≥0} (ha : Differentiable ℝ a)
    (hd : LipschitzWith K (fderiv ℝ a)) (x y : X) :
    ‖a (x+y) - a x - fderiv ℝ a x y‖ ≤ K * ‖y‖^2 := by
  have hb : ∀ z ∈ closedBall x ‖y‖, ‖fderiv ℝ a z - fderiv ℝ a x‖ ≤ K * ‖y‖ := by
    intro z hz
    rw [mem_closedBall, dist_eq_norm] at hz
    exact (hd.norm_sub_le _ _).trans (mul_le_mul_of_nonneg_left hz (by positivity))
  have hy : x+y ∈ closedBall x ‖y‖ := by rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
  have h := (convex_closedBall x ‖y‖).norm_image_sub_le_of_norm_fderiv_le'
    (fun z _ => ha z) hb (mem_closedBall_self (norm_nonneg _)) hy
  rwa [add_sub_cancel_left, mul_assoc, ← sq] at h

theorem comm_taylor (f l : X ≃ₜ X) {a b : X → X} {K L : ℝ≥0}
    (hf : ∀ x, f x = x + a x) (hl : ∀ x, l x = x + b x)
    (ha : Differentiable ℝ a) (hb : Differentiable ℝ b)
    (hA : LipschitzWith K (fderiv ℝ a)) (hB : LipschitzWith L (fderiv ℝ b))
    (x : X) :
    let z := f.symm (l.symm x)
    ‖commMap f l x - x - (fderiv ℝ a z (b z) - fderiv ℝ b z (a z))‖ ≤
      K * ‖b z‖^2 + L * ‖a z‖^2 := by
  let z := f.symm (l.symm x)
  dsimp only
  rw [comm_formula f l hf hl x]
  apply le_trans _ (add_le_add (taylor_shift ha hA z (b z)) (taylor_shift hb hB z (a z)))
  rw [sub_sub_sub_comm]
  exact norm_sub_le .. 

end HaefligerThurston.Factor
