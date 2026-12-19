import RowRate

/-!
# Simultaneous growth recurrence over all rows

The weighted quantity σ^P Y does not increase during a valid step.
Each exceptional step introduces just one possible new starting value.
A single constant covers the entire array, even at the exceptions.
-/

noncomputable section
namespace HaefligerThurston.RowRate
open HaefligerThurston.Summation HaefligerThurston.Assembly HaefligerThurston.Rapid
open Filter Real
variable {u : ℕ → ℝ} {C c : ℝ} {n : ℕ}


variable {Y : Row → ℝ} {P B : ℕ}

lemma eventual_nonincrease {Z : Row → ℝ} (initial : ∃ K : ℝ, ∀ ν, Z (ν,0) ≤ K)
    (step : ∀ᶠ q in cofinite, Z (q.1,q.2+1) ≤ Z q) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ q, Z q ≤ D := by
  obtain ⟨K,hK⟩ := initial
  obtain ⟨D,hD⟩ := ((eventually_cofinite.mp step).image
    (fun q : Row => Z (q.1,q.2+1))).exists_le
  refine ⟨max 1 (max K D),le_max_left _ _,?_⟩
  rintro ⟨ν,i⟩
  induction i with
  | zero => exact (hK ν).trans ((le_max_left _ _).trans (le_max_right _ _))
  | succ i ih =>
    by_cases e : Z (ν,i+1) ≤ Z (ν,i)
    · exact e.trans ih
    · exact (hD _ ⟨(ν,i),e,rfl⟩).trans ((le_max_right _ _).trans (le_max_right _ _))

namespace Seed
variable (h : Seed u)
include h

lemma weighted_step (q : Row)
    (e : Y (q.1,q.2+1) ≤ (sigma u q)⁻¹^P * Y q) :
    sigma u (q.1,q.2+1)^P * Y (q.1,q.2+1) ≤ sigma u q ^ P * Y q := by
  have hp := h.positive q
  apply (mul_le_mul_of_nonneg_left e (pow_nonneg (h.positive _).le P)).trans
  rw [sigma_succ,Prod.mk.eta,← pow_mul,Nat.mul_comm 2 P,pow_mul,pow_two,inv_pow]
  have hP := pow_pos hp P
  exact le_of_eq (by field_simp)

theorem weighted (P : ℕ) (initial : ∃ K : ℝ, ∀ ν, Y (ν,0) ≤ K)
    (step : ∀ᶠ q in cofinite, Y (q.1,q.2+1) ≤ (sigma u q)⁻¹^P * Y q) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ q, sigma u q ^ P * Y q ≤ D := by
  apply eventual_nonincrease (Z:=fun q => sigma u q ^ P * Y q)
  · obtain ⟨K,hK⟩ := initial
    refine ⟨max K 0,fun ν => ?_⟩
    exact (mul_le_mul_of_nonneg_left ((hK ν).trans (le_max_left _ _))
      (pow_nonneg (h.positive _).le P)).trans
      (mul_le_of_le_one_left (le_max_right _ _) (pow_le_one₀ (h.positive _).le (h.le_one _)))
  · exact step.mono (fun q e => h.weighted_step q e)

theorem uniform_bound (P B : ℕ) (hB : P ≤ B)
    (initial : ∀ ν, Y (ν,0) ≤ (u ν)⁻¹^B)
    (step : ∀ q, Y (q.1,q.2+1) ≤ (sigma u q)⁻¹^P * Y q) (q : Row) :
    Y q ≤ (sigma u q)⁻¹^B := by
  obtain ⟨ν,i⟩ := q
  induction i with
  | zero => rw [sigma_zero]; exact initial ν
  | succ i ih =>
    have hp := h.positive (ν,i)
    apply (step (ν,i)).trans
    apply (mul_le_mul_of_nonneg_left ih (pow_nonneg (inv_nonneg.mpr hp.le) P)).trans
    rw [← pow_add,sigma_succ,← inv_pow,← pow_mul]
    exact pow_le_pow_right₀ ((one_le_inv₀ hp).mpr (h.le_one _)) (by omega)

theorem uniform_bootstrap (P : ℕ)
    (initial : ∀ ν, Y (ν,0) ≤ (u ν)⁻¹^(P+3))
    (step : ∀ q, Y (q.1,q.2+1) ≤ (sigma u q)⁻¹^P * Y q) (q : Row) :
    Y q ≤ (sigma u q)⁻¹^(P+3) :=
  h.uniform_bound P _ (by omega) initial step q

theorem eventual_bound (P B : ℕ) (hB : P < B)
    (initial : ∃ K : ℝ, ∀ ν, Y (ν,0) ≤ K)
    (step : ∀ᶠ q in cofinite, Y (q.1,q.2+1) ≤ (sigma u q)⁻¹^P * Y q) :
    ∀ᶠ q in cofinite, Y q ≤ (sigma u q)⁻¹^B := by
  obtain ⟨D,hD,e⟩ := h.weighted P initial step
  have hd := zero_lt_one.trans_le hD
  filter_upwards [h.little (inv_pos.mpr hd)] with q hq
  have hp := h.positive q
  have a : D ≤ (sigma u q)⁻¹ := by
    simpa using inv_anti₀ hp hq
  calc
    Y q ≤ (sigma u q ^ P)⁻¹ * D := (le_inv_mul_iff₀ (pow_pos hp _)).mpr (e q)
    _ ≤ (sigma u q ^ P)⁻¹ * (sigma u q)⁻¹ := mul_le_mul_of_nonneg_left a (by positivity)
    _ = (sigma u q)⁻¹^(P+1) := by rw [pow_succ,inv_pow]
    _ ≤ _ := pow_le_pow_right₀ ((one_le_inv₀ hp).mpr (h.le_one _)) hB

theorem bootstrap (P : ℕ) (initial : ∃ K : ℝ, ∀ ν, Y (ν,0) ≤ K)
    (step : ∀ᶠ q in cofinite, Y (q.1,q.2+1) ≤ (sigma u q)⁻¹^P * Y q) :
    ∀ᶠ q in cofinite, Y q ≤ (sigma u q)⁻¹^(P+3) :=
  h.eventual_bound P _ (by omega) initial step

end Seed
end HaefligerThurston.RowRate
