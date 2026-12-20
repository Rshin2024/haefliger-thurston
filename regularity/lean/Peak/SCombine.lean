import Peak.WBase

/-! Joint angular and radial averaging with an arbitrary band mask. -/
noncomputable section
namespace Peak

private lemma sc_rect {α β : Type} [Fintype α] [Fintype β]
    (f : α → β → ℝ) (g : α → ℝ) :
    avg (fun t : α × β => f t.1 t.2 * g t.1) = avg (fun a => avg (f a) * g a) := by
  unfold avg
  rw [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul]
  simp_rw [← Finset.sum_mul, div_mul_eq_mul_div]
  rw [← Finset.sum_div]
  ring

private lemma sc_swap {α β : Type} [Fintype α] [Fintype β] (f : α → β → ℝ) :
    avg (fun a => avg (f a)) = avg (fun b => avg (fun a => f a b)) := by
  unfold avg
  rw [← Finset.sum_div, ← Finset.sum_div, Finset.sum_comm]
  ring

theorem s_combine {α β : Type} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
    {n : ℕ} (hn : 0 < n) {ε B : ℝ} (hB : 1 ≤ B)
    (mask : Fin n → Prop) [DecidablePred mask] (F cap : α → ℝ)
    (c : Fin n → α → β → ℝ) (hF : ∀ a, |F a| ≤ B) (hcap : avg cap ≤ 2*ε)
    (hc : ∀ a, avg (fun k => if mask k then |avg (c k a)| else 0) ≤ ε + cap a) :
    avg (fun k => if mask k then |avg (fun t : α × β => c k t.1 t.2 * F t.1)| else 0) ≤
      (3 * B)*ε := by
  let v (k : Fin n) (a : α) := if mask k then |avg (c k a)| * B else 0
  have point (k : Fin n) :
      (if mask k then |avg (fun t : α × β => c k t.1 t.2 * F t.1)| else 0) ≤
        avg (v k) := by
    by_cases hk : mask k
    · rw [ite_eq_left hk, sc_rect (c k) F]
      unfold avg
      rw [abs_div, abs_of_nonneg (Nat.cast_nonneg (Fintype.card α) : (0:ℝ) ≤ _)]
      refine div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans ?_)
        (Nat.cast_nonneg _)
      apply Finset.sum_le_sum
      intro a _
      rw [abs_mul]
      simp only [v, ite_eq_left hk]
      exact mul_le_mul_of_nonneg_left (hF a) (abs_nonneg _)
    · simp [v, hk, avg]
  have bound (a : α) : avg (fun k => v k a) ≤ (ε + cap a) * B := by
    have h := mul_le_mul_of_nonneg_right (hc a) (zero_le_one.trans hB)
    simpa only [v, avg, div_mul_eq_mul_div, Finset.sum_mul, ite_mul, zero_mul] using h
  have hα : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have ev : avg (fun a => (ε + cap a) * B) = (ε + avg cap) * B := by
    simp only [avg, ← Finset.sum_mul, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
  calc
    _ ≤ avg (fun k => avg (v k)) := by
      unfold avg
      refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun k _ => point k) ?_
      rw [Fintype.card_fin]
      exact_mod_cast hn.le
    _ = avg (fun a => avg (fun k => v k a)) := sc_swap v
    _ ≤ avg (fun a => (ε + cap a) * B) :=
      div_le_div_of_nonneg_right (Finset.sum_le_sum fun a _ => bound a) (Nat.cast_nonneg _)
    _ = (ε + avg cap) * B := ev
    _ ≤ (3 * B) * ε := by
      linarith only [mul_le_mul_of_nonneg_right hcap (zero_le_one.trans hB)]

end Peak
