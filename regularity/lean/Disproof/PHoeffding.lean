import Disproof.WBase

/-! An exponential-moment estimate for one finite uniform choice. -/
noncomputable section
namespace HTNegative.P

theorem one_exp_le {Ω : Type} [Fintype Ω] [Nonempty Ω] (f : Ω → ℝ) (d t : ℝ)
    (hd : 0 ≤ d) (ht : 0 ≤ t) (hsmall : t * d ≤ 1)
    (h : ∀ x y, |f x - f y| ≤ d) :
    avg (fun x => Real.exp (t * (f x - avg f))) ≤ Real.exp ((t * d)^2) := by
  have hc : 0 < (Fintype.card Ω : ℝ) := by exact_mod_cast Fintype.card_pos
  have centered (x : Ω) : |f x - avg f| ≤ d := by
    have he : f x - avg f = (∑ y : Ω, (f x - f y)) / (Fintype.card Ω : ℝ) := by
      rw [avg, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, sub_div, mul_div_cancel_left₀ _ hc.ne']
    rw [he, abs_div, abs_of_pos hc, div_le_iff₀ hc]
    calc
      _ ≤ ∑ y : Ω, |f x - f y| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Ω, d := Finset.sum_le_sum fun y _ => h x y
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  have point (x : Ω) :
      Real.exp (t * (f x - avg f)) ≤ Real.exp ((t*d)^2) + t * (f x - avg f) := by
    have hb : |t * (f x - avg f)| ≤ t * d := by
      rw [abs_mul, abs_of_nonneg ht]
      exact mul_le_mul_of_nonneg_left (centered x) ht
    have hs : (t * (f x - avg f))^2 ≤ (t*d)^2 := by
      rw [sq_le_sq, abs_of_nonneg (mul_nonneg ht hd)]
      exact hb
    have hr := (le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le (hb.trans hsmall))
    linarith only [hr, hs, Real.add_one_le_exp ((t*d)^2)]
  have zero : ∑ x : Ω, t * (f x - avg f) = 0 := by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, avg, mul_comm (Fintype.card Ω : ℝ), div_mul_cancel₀ _ hc.ne',
      sub_self, mul_zero]
  rw [avg, div_le_iff₀ hc]
  calc
    _ ≤ ∑ x : Ω, (Real.exp ((t*d)^2) + t * (f x - avg f)) :=
      Finset.sum_le_sum fun x _ => point x
    _ = _ := by
      rw [Finset.sum_add_distrib, zero, add_zero, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, mul_comm]

end HTNegative.P
