import Collar

/-!
# Uniform changes of scale for a core radius from one to two
-/

noncomputable section
namespace HaefligerThurston.Collar
open Rapid Set
abbrev Radius := ↥(Icc (1:ℝ) 2)

def half (b : Param) : Param := ⟨b.val / 2,by
  constructor <;> linarith [b.property.1,b.property.2]⟩

lemma half_power (b : Param) (d : ℕ) :
    (half b).val⁻¹ ^ d = 2^d * b.val⁻¹ ^ d := by
  change (b.val / 2)⁻¹ ^ d = _
  rw [inv_div,div_eq_mul_inv,mul_pow]

lemma radius_ge (r : Radius) : 1 ≤ r.val := r.property.1
lemma radius_le (r : Radius) : r.val ≤ 2 := r.property.2
lemma radius_strict (r : Radius) : 0 < r.val := zero_lt_one.trans_le (radius_ge r)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def zoom (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (r : Radius) : E ≃L[ℝ] E where
  toFun x := r.val • x
  invFun x := r.val⁻¹ • x
  map_add' := smul_add _
  map_smul' := fun a x => smul_comm _ a x
  left_inv := fun _ => inv_smul_smul₀ (radius_strict r).ne' _
  right_inv := fun _ => smul_inv_smul₀ (radius_strict r).ne' _
  continuous_toFun := continuous_const.smul continuous_id
  continuous_invFun := continuous_const.smul continuous_id

lemma zoom_norm (r : Radius) (x : E) : ‖zoom E r x‖ = r.val * ‖x‖ := by
  change ‖r.val • x‖ = _
  rw [norm_smul,Real.norm_of_nonneg (radius_strict r).le]

lemma back_norm (r : Radius) (x : E) : ‖(zoom E r).symm x‖ = r.val⁻¹ * ‖x‖ := by
  change ‖r.val⁻¹ • x‖ = _
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (radius_strict r).le)]

lemma zoom_le (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (r : Radius) :
    ‖(zoom E r).toContinuousLinearMap‖ ≤ 2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro x
  exact (zoom_norm r x).le.trans (mul_le_mul_of_nonneg_right (radius_le r) (norm_nonneg _))

lemma back_le (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (r : Radius) :
    ‖(zoom E r).symm.toContinuousLinearMap‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  exact (back_norm r x).le.trans
    (mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ (radius_ge r)) (norm_nonneg _))

lemma back_inside (r : Radius) {x : E} (hx : ‖x‖ ≤ r.val) : ‖(zoom E r).symm x‖ ≤ 1 := by
  rwa [back_norm,inv_mul_le_iff₀ (radius_strict r),mul_one]

lemma back_outside (r : Radius) {x : E} (hx : r.val < ‖x‖) : 1 < ‖(zoom E r).symm x‖ := by
  rwa [back_norm,lt_inv_mul_iff₀ (radius_strict r),mul_one]

lemma half_add (r : Radius) (b : Param) :
    r.val * (1 + (half b).val) ≤ r.val + b.val := by
  change r.val * (1+b.val/2) ≤ _
  nlinarith [mul_le_mul_of_nonneg_right (radius_le r) b.property.1.le]

end HaefligerThurston.Collar
