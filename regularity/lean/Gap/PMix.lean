import Gap.Targets

namespace Gap.P

/-- Average a pointwise bound by the sum of the level contributions and
a uniform remainder. -/
theorem mix_avg {Ω : Type} [Fintype Ω] [Nonempty Ω] {j : ℕ}
    (f : Ω → ℝ) (c : ℕ → Ω → ℝ) {u b : ℝ}
    (upper : ∀ l, f l ≤ (∑ v ∈ Finset.range (j+1), c v l) + b)
    (layer : ∀ v, v ≤ j → avg (c v) ≤ u) :
    avg f ≤ ((j+1 : ℕ) : ℝ) * u + b := by
  have hc : 0 < (Fintype.card Ω : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  calc
    avg f ≤ avg (fun l => (∑ v ∈ Finset.range (j+1), c v l) + b) :=
      div_le_div_of_nonneg_right (Finset.sum_le_sum fun l _ => upper l) hc.le
    _ = (∑ v ∈ Finset.range (j+1), avg (c v)) + b := by
      unfold avg
      rw [Finset.sum_add_distrib, Finset.sum_comm, add_div, ← Finset.sum_div,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm _ b,
        mul_div_cancel_right₀ _ hc.ne']
    _ ≤ (∑ _v ∈ Finset.range (j+1), u) + b :=
      add_le_add (Finset.sum_le_sum fun v hv =>
        layer v (Nat.le_of_lt_succ (Finset.mem_range.mp hv))) le_rfl
    _ = ((j+1 : ℕ) : ℝ) * u + b := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

end Gap.P
