import FiniteDirect.EvenData

/-!
# A finite packing parameter in every dimension above the scaling exponent

There are M^n cells. Shrinking each by 1/(8nM) increases displacement
jets by at most (8nM)^(r-1). For r ≤ n, one spare power of M absorbs
the composition estimate and a factor of two.
-/
noncomputable section
namespace HTFamily.G.Packing

theorem choose_count (n r : ℕ) (hr : 1 ≤ r) (hn : r ≤ n) :
    ∃ M : ℕ, 0 < M ∧ 0 < ratio n M ∧ ratio n M ≤ 1 ∧
      ∀ ε : ℝ, 0 < ε → step r (M^n) ε ≤ ε/2 * ratio n M ^ (r-1) := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hr.trans hn
  have hn₀ : (0:ℝ) < n := zero_lt_one.trans_le hn'
  have hc : 0 < cost r := by unfold cost; positivity
  obtain ⟨M,hM⟩ := exists_nat_gt (2 * cost r * (8 * (n : ℝ)) ^ (r-1))
  have hp : (0:ℝ) < M := lt_trans (by positivity) hM
  have hM₀ : 0 < M := by exact_mod_cast hp
  have hM₁ : (1:ℝ) ≤ M := by exact_mod_cast hM₀
  refine ⟨M,hM₀,by unfold ratio; positivity,?_,?_⟩
  · unfold ratio
    rw [div_le_one (by positivity)]
    exact one_le_mul_of_one_le_of_one_le (by linarith) hM₁
  intro ε he
  have h : 2 * cost r * (8 * (n : ℝ) * M)^(r-1) ≤ (M:ℝ)^n := by
    rw [mul_pow, ←mul_assoc]
    refine (mul_le_mul_of_nonneg_right hM.le (by positivity)).trans ?_
    rw [←pow_succ', Nat.sub_add_cancel hr]
    exact pow_le_pow_right₀ hM₁ hn
  unfold step ratio
  rw [Nat.cast_pow, div_pow, one_pow]
  field_simp
  nlinarith

end HTFamily.G.Packing
