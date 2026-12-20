import Family.PBasis

namespace HTFamily.P

/-- One mesh and one rounding scale for the value, derivative and weight estimates. -/
theorem probe_scales {d : ℕ} {C X : ℝ} (hC : 1 ≤ C) (hX : 1 ≤ X) :
    ∃ t η : ℝ, 0 < t ∧ t ≤ 1 ∧ 0 < η ∧ η ≤ 1 ∧
      t⁻¹ = (4*C+N d+(N d)^2+2)*X^6 ∧ η⁻¹ = (4*C+N d+(N d)^2+2)*X^12 ∧
      (∀ u : ℝ, 0 ≤ u → u ≤ t →
        2*C*u^2 + N d*η + (N d)^2*η*u ≤ (X^12)⁻¹) ∧
      (∀ u : ℝ, 0 ≤ u → u ≤ t →
        2*C*u + (N d)^2*η ≤ (X^6)⁻¹) ∧
      2*C*t + η ≤ X⁻¹ := by
  let B := 4*C + N d + (N d)^2 + 2
  let t := (B * X^6)⁻¹
  let η := (B * X^12)⁻¹
  have hN : 0 ≤ N d := by unfold N; positivity
  have hX0 := zero_lt_one.trans_le hX
  have hB : 1 ≤ B := by unfold B; linarith [sq_nonneg (N d)]
  have hB0 := zero_lt_one.trans_le hB
  have h2C : 0 ≤ 2*C := by linarith
  have ht : 0 < t := by unfold t; positivity
  have hη : 0 < η := by unfold η; positivity
  have ht1 : t ≤ 1 :=
    inv_le_one_of_one_le₀ (one_le_mul_of_one_le_of_one_le hB (one_le_pow₀ hX))
  have hηt : η ≤ t := inv_anti₀ (by positivity : 0 < B * X^6)
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hX (by decide : 6 ≤ 12)) hB0.le)
  have et : B*t = (X^6)⁻¹ := by unfold t; field_simp
  have eη : B*η = (X^12)⁻¹ := by unfold η; field_simp
  have ht2 : t^2 ≤ η := calc
    _ ≤ B*t^2 := le_mul_of_one_le_left (sq_nonneg _) hB
    _ = η := by unfold t η; field_simp
  refine ⟨t, η, ht, ht1, hη, hηt.trans ht1, inv_inv _, inv_inv _, ?_, ?_, ?_⟩
  · intro u hu hut
    calc
      _ ≤ 2*C*η + N d*η + (N d)^2*η :=
        add_le_add (add_le_add
          (mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ hu hut 2).trans ht2) h2C) le_rfl)
          (mul_le_of_le_one_right (mul_nonneg (sq_nonneg _) hη.le) (hut.trans ht1))
      _ = (2*C + N d + (N d)^2)*η := by ring
      _ ≤ B*η := mul_le_mul_of_nonneg_right (by unfold B; linarith) hη.le
      _ = _ := eη
  · intro u _ hut
    calc
      _ ≤ 2*C*t + (N d)^2*t :=
        add_le_add (mul_le_mul_of_nonneg_left hut h2C)
          (mul_le_mul_of_nonneg_left hηt (sq_nonneg _))
      _ = (2*C + (N d)^2)*t := (add_mul _ _ _).symm
      _ ≤ B*t := mul_le_mul_of_nonneg_right (by unfold B; linarith) ht.le
      _ = _ := et
  · calc
      _ ≤ 2*C*t + t := add_le_add le_rfl hηt
      _ = (2*C + 1)*t := by rw [add_mul, one_mul]
      _ ≤ B*t := mul_le_mul_of_nonneg_right (by unfold B; linarith [sq_nonneg (N d)]) ht.le
      _ = (X^6)⁻¹ := et
      _ ≤ _ := inv_anti₀ hX0 (le_self_pow₀ hX (by decide : 6 ≠ 0))

end HTFamily.P
