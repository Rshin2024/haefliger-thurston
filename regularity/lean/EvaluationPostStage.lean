import EvaluationPostResult
/-!
# The stage radii and a clock bound exponential in the stage index
-/
noncomputable section
namespace HaefligerThurston.Post
open Width
def stageRadius (i : ℕ) : Radius :=
  ⟨2 - ((2:ℝ)^i)⁻¹,by
    have h : ((2:ℝ)^i)⁻¹ ≤ 1 :=
      (inv_le_one₀ (by positivity)).mpr (one_le_pow₀ (by norm_num))
    have hp : 0 < ((2:ℝ)^i)⁻¹ := by positivity
    exact ⟨by linarith,by linarith⟩⟩

def stageWidth (i : ℕ) : Param :=
  ⟨((2:ℝ)^(i+6))⁻¹,by
    exact ⟨by positivity,(inv_le_one₀ (by positivity)).mpr (one_le_pow₀ (by norm_num))⟩⟩

def fourth (σ : Param) : Param :=
  ⟨σ.val^4,pow_pos σ.property.1 _,pow_le_one₀ σ.property.1.le σ.property.2⟩

lemma width_inv (i : ℕ) : (stageWidth i).val⁻¹ = 2^(i+6) := inv_inv _

@[simp] lemma radius_zero : (stageRadius 0).val = 1 := by norm_num [stageRadius]

lemma stage_gap (i : ℕ) :
    (stageRadius (i+1)).val = (stageRadius i).val + 32 * (stageWidth i).val := by
  simp only [stageRadius,stageWidth,pow_add,mul_inv_rev,pow_one]
  ring

lemma stage_room (i : ℕ) :
    (stageRadius i).val + 4 * (stageWidth i).val ≤ (stageRadius (i+1)).val := by
  rw [stage_gap]
  linarith [(stageWidth i).property.1]

lemma stage_inside (i : ℕ) : (stageRadius i).val + 4 * (stageWidth i).val ≤ 2 :=
  (stage_room i).trans (stageRadius (i+1)).property.2

lemma width_price (i A : ℕ) :
    (stageWidth i).val⁻¹^A ≤ ((2:ℝ)^(6*A))^(i+1) := by
  rw [width_inv,←pow_mul,←pow_mul]
  apply pow_le_pow_right₀ (by norm_num)
  rw [mul_right_comm 6]
  exact Nat.mul_le_mul_right _ (by omega)

lemma absorb (i A : ℕ) {C : ℝ} (hC : 1 ≤ C) :
    C * (stageWidth i).val⁻¹^A ≤ (C * 2^(6*A))^(i+1) := by
  rw [mul_pow]
  exact mul_le_mul (le_self_pow₀ hC (by omega)) (width_price i A)
    (pow_nonneg (inv_pos.mpr (stageWidth i).property.1).le _) (zero_le_one.trans (one_le_pow₀ hC))

lemma sqrt_fourth (σ : Param) : Real.sqrt (fourth σ).val = σ.val^2 := by
  change Real.sqrt (σ.val^4) = _
  rw [show σ.val^4=(σ.val^2)^2 by ring,Real.sqrt_sq (sq_nonneg _)]

lemma low_fourth (σ : Param) : (fourth σ).val^5 = σ.val^20 := by
  change (σ.val^4)^5 = _
  rw [←pow_mul]

namespace Gate
variable {r : ℕ} (q : Gate r)

def scale := q.δ⁻¹ * 2^(6*q.A)

lemma scale_one : 1 ≤ q.scale :=
  one_le_mul_of_one_le_of_one_le ((one_le_inv₀ q.pos).mpr q.small)
    (one_le_pow₀ (by norm_num))

lemma applies {σ : Param} (i : ℕ) (hu : σ.val * q.scale^(i+1) ≤ 1) :
    q.Valid (fourth σ) (stageWidth i) := by
  have h := (mul_le_mul_of_nonneg_left
    (absorb i q.A ((one_le_inv₀ q.pos).mpr q.small)) σ.property.1.le).trans hu
  rw [mul_left_comm,inv_mul_le_iff₀ q.pos,mul_one] at h
  have h₁ : (fourth σ).val ≤ σ.val := by
    change σ.val^4 ≤ σ.val; simpa using pow_le_pow_of_le_one σ.property.1.le σ.property.2 (by decide : 1 ≤ 4)
  exact (mul_le_mul_of_nonneg_right h₁
    (pow_nonneg (inv_pos.mpr (stageWidth i).property.1).le _)).trans h

end Gate
end HaefligerThurston.Post
