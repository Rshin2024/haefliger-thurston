import FactorGNAdjacent

/-!
# Gagliardo–Nirenberg interpolation: normalization

At order j the standard interpolation expression is multiplied by
(2m)^(j(m−j)). This harmless order-dependent factor equals one at
both endpoints and forces a strict maximum principle at interior orders.
-/

noncomputable section
namespace HaefligerThurston.Factor.GN
open Real MeasureTheory
open scoped ContDiff

def level (m : ℕ) (B H : ℝ) (j : ℕ) : ℝ :=
  (2*(m:ℝ)) ^ ((j:ℝ) * ((m:ℝ)-j)) * B ^ (1-(j:ℝ)/m) * H ^ ((j:ℝ)/m)

lemma level_pos {m : ℕ} {B H : ℝ} (hm : 0 < m) (hb : 0 < B) (hh : 0 < H) (j : ℕ) :
    0 < level m B H j := by unfold level; positivity

lemma level_zero (m : ℕ) (B H : ℝ) : level m B H 0 = B := by simp [level]

lemma level_top {m : ℕ} (hm : 0 < m) (B H : ℝ) : level m B H m = H := by
  have hp : (0:ℝ) < m := by positivity
  simp [level,hp.ne']

lemma power_top {m : ℕ} (hm : 0 < m) : power m m = 2 := by
  unfold power; rw [max_eq_left hm]; field_simp

lemma level_relation {m j : ℕ} {B H : ℝ} (hj : 0 < j) (hj' : j < m)
    (hb : 0 < B) (hh : 0 < H) :
    (level m B H (j-1) * level m B H (j+1)) * (2*(m:ℝ))^2 =
      level m B H j * level m B H j := by
  have hm := hj.trans hj'
  have hp : 0 < 2*(m:ℝ) := by positivity
  let A := 2*(m:ℝ)
  let t := (j:ℝ)
  have h1 : A ^ ((t-1)*(m-(t-1))) * A ^ ((t+1)*(m-(t+1))) * A^2 =
      A ^ (t*(m-t)) * A ^ (t*(m-t)) := by
    rw [← rpow_add hp,← rpow_two A,← rpow_add hp,← rpow_add hp]
    congr 1
    ring
  have h2 : B ^ (1-(t-1)/m) * B ^ (1-(t+1)/m) = B ^ (1-t/m) * B ^ (1-t/m) := by
    rw [← rpow_add hb,← rpow_add hb]
    congr 1
    ring
  have h3 : H ^ ((t-1)/m) * H ^ ((t+1)/m) = H ^ (t/m) * H ^ (t/m) := by
    rw [← rpow_add hh,← rpow_add hh]
    congr 1
    ring
  unfold level
  rw [Nat.cast_sub hj,Nat.cast_add,Nat.cast_one]
  calc
    _ = (A ^ ((t-1)*(m-(t-1))) * A ^ ((t+1)*(m-(t+1))) * A^2) *
        (B ^ (1-(t-1)/m) * B ^ (1-(t+1)/m)) * (H ^ ((t-1)/m) * H ^ ((t+1)/m)) := by
      unfold A t; ring
    _ = _ := by rw [h1,h2,h3]; unfold A t; ring

lemma strict_gap {m j : ℕ} {B H : ℝ} (hj : 0 < j) (hj' : j < m)
    (hb : 0 < B) (hh : 0 < H) :
    (power m j - 1) * (level m B H (j+1) / level m B H j) <
      level m B H j / level m B H (j-1) := by
  have hm := hj.trans hj'
  have hl := level_pos hm hb hh
  have h1 := hl j
  have h2 := hl (j-1)
  have h3 := hl (j+1)
  have h4 : power m j - 1 < (2*(m:ℝ))^2 := by
    nlinarith [(interior hj hj').2.1, show (1:ℝ) ≤ m by exact_mod_cast hm]
  apply (mul_lt_mul_of_pos_right h4 (div_pos h3 h1)).trans_eq
  rw [← mul_div_assoc,div_eq_div_iff h1.ne' h2.ne']
  linarith only [level_relation hj hj' hb hh]

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

def normalized (A : ℝ) (f : X → ℝ) : X → ℝ := A⁻¹ • f

lemma normalized_smooth {f : X → ℝ} (hf : ContDiff ℝ ∞ f) (A : ℝ) :
    ContDiff ℝ ∞ (normalized A f) := hf.const_smul A⁻¹

omit [NormedSpace ℝ X] in
lemma normalized_compact {f : X → ℝ} (hf : HasCompactSupport f) (A : ℝ) :
    HasCompactSupport (normalized A f) :=
  hf.comp_left (g := fun t => A⁻¹*t) (by simp)

lemma normalized_deriv {f g : X → ℝ} (hf : ContDiff ℝ ∞ f) {v : X}
    (hd : ∀ x, fderiv ℝ f x v = g x) {A B : ℝ} (hb : 0 < B) (x : X) :
    fderiv ℝ (normalized A f) x v = B/A * normalized B g x := by
  unfold normalized
  rw [fderiv_const_smul (hf.differentiable (by simp) x),smul_apply,hd,
    Pi.smul_apply,smul_eq_mul,smul_eq_mul]
  have he : B/A * B⁻¹ = A⁻¹ := by field_simp
  rw [← mul_assoc,he]

variable [MeasurableSpace X] (μ : Measure X)

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
lemma normalized_moment {f : X → ℝ} {A : ℝ} (ha : 0 < A) (p : ℝ) :
    moment μ p f = A^p * moment μ p (normalized A f) := by
  unfold moment
  rw [← integral_const_mul]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  change |f x| ^ p = A ^ p * |A⁻¹ * f x| ^ p
  rw [← mul_rpow ha.le (abs_nonneg _),abs_mul,abs_of_pos (inv_pos.mpr ha),
    mul_inv_cancel_left₀ ha.ne']

end HaefligerThurston.Factor.GN
