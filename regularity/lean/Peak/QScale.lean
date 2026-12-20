import Peak.QMask
import Peak.QDyad

/-! Cut down to a fixed small-displacement neighborhood. -/
noncomputable section
namespace Peak.Q
open Metric MeasureTheory Filter
open scoped Topology
variable {d : Shape} {n : ℕ}

lemma scale {B t : ℝ} (hb : 0 ≤ B) (ht : 0 < t) :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, B*n ≤ band n k * t := by
  have hw : Tendsto wh atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)
  filter_upwards [hw.eventually (eventually_ge_atTop (B/t))] with n hn
  intro k
  have h₁ : 1 ≤ wh n := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)
  have h₂ : (n:ℝ) ≤ wh n := by
    unfold wh
    exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
  calc
    _ ≤ B * wh n := mul_le_mul_of_nonneg_left h₂ hb
    _ ≤ (wh n * t) * wh n :=
      mul_le_mul_of_nonneg_right ((div_le_iff₀ ht).mp hn) (zero_le_one.trans h₁)
    _ = wh n ^ 2 * t := by ring
    _ ≤ band n k * t :=
      mul_le_mul_of_nonneg_right
        ((pow_le_pow_right₀ h₁ (by decide : 2 ≤ 10)).trans (band_floor n k)) ht.le

def pay (g h : D d) (t : ℝ) (y : E d) :=
  if dist (g y) (h y) ≤ t then
    ‖fderiv ℝ (g : E d → E d) y - fderiv ℝ (h : E d → E d) y‖ else 0

lemma pay_nonneg (g h : D d) (t : ℝ) (y : E d) : 0 ≤ pay g h t y := by
  unfold pay
  split <;> simp

lemma slow_unit {N : ℕ → ℕ} {W : ℕ → Weight d} (h : Slow N W) :
    ∀ᶠ m in atTop, ∀ k, k < N m → ∀ y z, |W m k y - W m k z| ≤
      band (N m) k * dist y z := by
  obtain ⟨η,hη,hlip⟩ := h.lip
  filter_upwards [hη.eventually (ge_mem_nhds zero_lt_one)] with m hm
  intro k hk y z
  exact (hlip m k hk y z).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_left (band_pos _ _).le (show η m ≤ 1 from hm)) dist_nonneg)

lemma slow_cts {N : ℕ → ℕ} {W : ℕ → Weight d} (h : Slow N W) (m k : ℕ)
    (hk : k < N m) : Continuous (W m k) := by
  obtain ⟨η,_,hlip⟩ := h.lip
  exact (LipschitzWith.of_dist_le_mul
    (K := ⟨|η m * band (N m) k|, abs_nonneg _⟩) (fun y z => by
      rw [Real.dist_eq]
      exact (hlip m k hk y z).trans
        (mul_le_mul_of_nonneg_right (le_abs_self _) dist_nonneg))).continuous

end Peak.Q
