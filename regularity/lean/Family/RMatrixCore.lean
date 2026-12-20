import Family.CMat
import Family.CGroup
import Family.CEntry
import Family.CDet
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! Duality for the coordinate transpose and uniform invertibility of actor derivatives. -/
noncomputable section
namespace HTFamily
variable {d : ℕ}

theorem r_trans_adjoint (A : Matrix d) (θ : E d) :
    trans A θ = ContinuousLinearMap.adjoint A θ := by
  ext i
  change inner ℝ θ (A (basis i)) = (ContinuousLinearMap.adjoint A θ) i
  rw [← ContinuousLinearMap.adjoint_inner_left]
  simp [basis, EuclideanSpace.inner_single_right]

theorem r_trans_inner (A : Matrix d) (θ x : E d) :
    inner ℝ (trans A θ) x = inner ℝ θ (A x) := by
  rw [r_trans_adjoint, ContinuousLinearMap.adjoint_inner_left]

theorem r_trans_norm_le (A : Matrix d) (θ : E d) :
    ‖trans A θ‖ ≤ ‖A‖ * ‖θ‖ := by
  rw [r_trans_adjoint]
  simpa using (ContinuousLinearMap.adjoint A).le_opNorm θ

theorem r_trans_dist_le (A B : Matrix d) (θ : E d) :
    dist (trans A θ) (trans B θ) ≤ ‖A - B‖ * ‖θ‖ := by
  rw [dist_eq_norm, r_trans_adjoint, r_trans_adjoint, ← sub_apply,
    ← map_sub]
  simpa only [LinearIsometryEquiv.norm_map] using (ContinuousLinearMap.adjoint (A-B)).le_opNorm θ

theorem r_trans_fderiv_mul {f g : D d} {C C' : ℝ} (hf : ctrl C f) (hg : ctrl C' g)
    (x θ : E d) :
    trans (fderiv ℝ (g : E d → E d) x) (trans (fderiv ℝ (f : E d → E d) (g x)) θ) =
      trans (fderiv ℝ ((f*g : D d) : E d → E d) x) θ := by
  apply ext_inner_right ℝ
  intro v
  rw [r_trans_inner, r_trans_inner, r_trans_inner]
  change _ = inner ℝ θ (fderiv ℝ ((f : E d → E d) ∘ (g : E d → E d)) x v)
  rw [fderiv_comp x (hf.1.regular.differentiable (by simp) _)
    (hg.1.regular.differentiable (by simp) _)]
  rfl

variable [NeZero d]

theorem ctrl.trans_lower {f : D d} {C : ℝ} (hf : ctrl C f) (x θ : E d) :
    ‖θ‖ ≤ (C + 1) * ‖trans (fderiv ℝ (f : E d → E d) x) θ‖ := by
  have he := r_trans_fderiv_mul hf hf.inv (f x) θ
  rw [mul_inv_cancel, show f⁻¹ (f x) = x from f.symm_apply_apply x] at he
  have hi : trans (fderiv ℝ ((1 : D d) : E d → E d) (f x)) θ = θ := by
    change trans (fderiv ℝ (id : E d → E d) (f x)) θ = θ
    rw [fderiv_id, r_trans_adjoint, ContinuousLinearMap.adjoint_id]
    rfl
  rw [hi] at he
  calc
    ‖θ‖ = ‖trans (fderiv ℝ ((f⁻¹ : D d) : E d → E d) (f x))
        (trans (fderiv ℝ (f : E d → E d) x) θ)‖ := congrArg norm he.symm
    _ ≤ _ := (r_trans_norm_le _ _).trans
      (mul_le_mul_of_nonneg_right (hf.inv.fderiv_bound (f x)) (norm_nonneg _))

theorem ctrl.matOK {f : D d} {C : ℝ} (hf : ctrl C f) (x : E d) :
    MatOK C (fderiv ℝ (f : E d → E d) x) :=
  ⟨hf.fderiv_bound x, hf.trans_lower x, hf.det_pos x⟩

end HTFamily
