import RowsWeights
import RapidEstimate

/-!
# Rapid double-exponential scales on the actual rows

The seed varies with ν and the i-th stage squares the preceding
scale. All eventual statements use the cofinite filter on pairs.
-/

noncomputable section
namespace HaefligerThurston.RowRate
open HaefligerThurston.Summation HaefligerThurston.Assembly HaefligerThurston.Rapid
open Filter Real
variable {u : ℕ → ℝ} {C c : ℝ} {n : ℕ}


structure Seed (u : ℕ → ℝ) : Prop where
  pos : ∀ ν, 0 < u ν
  bound : ∃ c : ℝ, c < 1 ∧ ∀ ν, u ν ≤ c
  rapid : Rates.Rapid wt u

def sigma (u : ℕ → ℝ) (q : Row) := u q.1 ^ (2^q.2 : ℕ)

@[simp] lemma sigma_zero (u : ℕ → ℝ) (ν : ℕ) : sigma u (ν,0) = u ν := by simp [sigma]

lemma sigma_succ (u : ℕ → ℝ) (ν i : ℕ) :
    sigma u (ν,i+1) = sigma u (ν,i)^2 := by
  change u ν ^ (2^(i+1) : ℕ) = (u ν ^ (2^i : ℕ))^2
  rw [pow_succ,pow_mul]

lemma bill_top : Tendsto Rows.bill cofinite atTop := by
  apply tendsto_atTop.mpr
  intro M
  obtain ⟨N,hN⟩ := eventually_atTop.mp (wt_top.eventually (eventually_ge_atTop M))
  obtain ⟨I,hI⟩ := exists_nat_ge M
  apply eventually_cofinite.mpr
  apply ((Set.finite_Iic N).prod (Set.finite_Iic I)).subset
  rintro ⟨ν,i⟩ h
  change ¬ M ≤ wt ν + (i:ℝ) + 1 at h
  constructor
  · change ν ≤ N
    by_contra! hn
    exact h (by linarith [hN ν hn.le,Nat.cast_nonneg (α:=ℝ) i])
  · change i ≤ I
    by_contra! hi
    exact h (by linarith [wt_nn ν, show (I:ℝ) ≤ i by exact_mod_cast hi.le])

lemma exponent (i N : ℕ) : 1 + N*(i+1-N) ≤ 2^i := by
  by_cases h : i < N
  · rw [Nat.sub_eq_zero_of_le h,mul_zero,add_zero]
    exact Nat.one_le_pow _ _ (by decide)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt h)
  rw [pow_add, show N+j+1-N=j+1 by omega]
  have a := Nat.mul_le_mul (show N+1 ≤ 2^N from Nat.lt_two_pow_self)
    (show j+1 ≤ 2^j from Nat.lt_two_pow_self)
  rw [Nat.succ_mul] at a
  omega

namespace Seed
variable (h : Seed u)
include h

lemma lt (ν : ℕ) : u ν < 1 := by
  obtain ⟨_,hc,e⟩ := h.bound
  exact (e _).trans_lt hc

lemma positive (q : Row) : 0 < sigma u q := pow_pos (h.pos _) _

lemma upper (q : Row) : sigma u q ≤ u q.1 := by
  rw [sigma]
  exact pow_le_of_le_one (h.pos _).le (h.lt _).le (by positivity)

lemma le_one (q : Row) : sigma u q ≤ 1 := (h.upper q).trans (h.lt _).le

lemma lt_one (q : Row) : sigma u q < 1 := (h.upper q).trans_lt (h.lt _)

lemma grid : Rates.Rapid Rows.bill (sigma u) := by
  intro M hm
  obtain ⟨c,hc,e⟩ := h.bound
  obtain ⟨N,hN⟩ := exists_pow_lt_of_lt_one (exp_pos (-M)) hc
  obtain ⟨D,hD,hb⟩ := h.rapid M hm
  refine ⟨D * exp (M*N),by positivity,?_⟩
  rintro ⟨ν,i⟩
  let j := i+1-N
  have hu := h.pos ν
  have hi : (i:ℝ)+1-N ≤ (j:ℝ) := by
    have : i+1 ≤ j+N := by unfold j; omega
    have a : (i:ℝ)+1 ≤ (j:ℝ)+N := by exact_mod_cast this
    linarith
  calc
    sigma u (ν,i) ≤ u ν ^ (1+N*j) :=
      pow_le_pow_of_le_one (h.pos ν).le (h.lt ν).le (exponent i N)
    _ = u ν * (u ν ^ N)^j := by rw [pow_add,pow_one,pow_mul]
    _ ≤ (D * exp (-M*wt ν)) * exp (-M)^j := by
      have a := (pow_le_pow_left₀ (h.pos ν).le (e ν) N).trans hN.le
      exact mul_le_mul (hb _) (pow_le_pow_left₀ (by positivity) a _) (by positivity) (by positivity)
    _ ≤ D * exp (M*N) * exp (-M*Rows.bill (ν,i)) := by
      rw [← exp_nat_mul,mul_assoc,mul_assoc D (exp _),← exp_add,← exp_add]
      apply mul_le_mul_of_nonneg_left _ hD
      rw [exp_le_exp]
      change -M * wt ν + (j:ℝ)* -M ≤ M * ↑N + -M * (wt ν + ↑i + 1)
      nlinarith [mul_le_mul_of_nonneg_left hi hm.le]

lemma little {e : ℝ} (he : 0 < e) : ∀ᶠ q in cofinite, sigma u q ≤ e :=
  rate_little bill_top h.grid he

lemma exponential (hC : 1 ≤ C) :
    Rates.Rapid Rows.bill (fun q => sigma u q * C^(q.2+1)) := by
  have hc := log_nonneg hC
  have hp := zero_lt_one.trans_le hC
  apply h.grid.cost zero_le_one hc
  intro q
  rw [one_mul,mul_comm (sigma _ _)]
  apply mul_le_mul_of_nonneg_right _ (h.positive q).le
  rw [← exp_log hp,← exp_nat_mul,log_exp,exp_le_exp,Nat.cast_succ]
  unfold Rows.bill
  nlinarith [mul_nonneg hc (wt_nn q.1)]

theorem absorb (hC : 1 ≤ C) : ∀ᶠ q in cofinite, sigma u q * C^(q.2+1) ≤ 1 :=
  rate_little bill_top (h.exponential hC) zero_lt_one

theorem uniform_absorb (hC : 1 ≤ C) (small : ∀ ν, u ν * C ≤ 1) (q : Row) :
    sigma u q * C^(q.2+1) ≤ 1 := by
  have hp := zero_lt_one.trans_le hC
  apply le_trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one (h.pos q.1).le (h.lt _).le
      (show q.2+1 ≤ 2^q.2 from Nat.lt_two_pow_self)) (by positivity : 0 ≤ C^(q.2+1)))
  rw [← mul_pow]
  exact pow_le_one₀ (mul_nonneg (h.pos _).le hp.le) (small _)

end Seed
end HaefligerThurston.RowRate
