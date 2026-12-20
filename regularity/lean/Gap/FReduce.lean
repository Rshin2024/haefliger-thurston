import Gap.FData
import Gap.MBase

/-! Reduction by the greatest common power of the prime in an even word. -/
namespace Gap.F

variable {p j : ℕ} {X : Mat ℤ}

private theorem div_index_le (hp : p.Prime) (hx : X.det = (p : ℤ)^(2*j))
    {b : ℕ} (h : Div ((p : ℤ)^b) X) : b ≤ j := by
  obtain ⟨Z,hZ⟩ := h
  rw [hZ, Mat.det_scale, ← pow_mul] at hx
  have hdiv : (p : ℤ)^(b*2) ∣ (p : ℤ)^(2*j) := ⟨Z.det, hx.symm⟩
  have hnat : p^(b*2) ∣ p^(2*j) := by exact_mod_cast hdiv
  have hle := Nat.le_of_dvd (pow_pos hp.pos _) hnat
  by_contra hbj
  exact (not_lt_of_ge hle) (pow_lt_pow_right₀ hp.one_lt (by omega))

/-- Keep the exponent of the reduced denominator and a primitive matrix.
    The real normalized action is unchanged. -/
theorem reduce (hp : p.Prime) (hx : X.det = (p : ℤ)^(2*j)) :
    ∃ v : ℕ, ∃ Z : Mat ℤ, v ≤ j ∧ Z.det = (p : ℤ)^(2*v) ∧
      X = Mat.scale ((p : ℤ)^(j-v)) Z ∧ ¬Div ((p : ℤ)^(j-v+1)) X ∧
      X.normalize ((p : ℝ)^j) = Z.normalize ((p : ℝ)^v) := by
  classical
  let S := (Finset.range (j+1)).filter fun b => Div ((p : ℤ)^b) X
  have hS : S.Nonempty := by
    refine ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos j), X, ?_⟩⟩
    rw [pow_zero, Mat.one_scale]
  let b := S.max' hS
  have hb : Div ((p : ℤ)^b) X := (Finset.mem_filter.mp (S.max'_mem hS)).2
  have hbj := div_index_le hp hx hb
  have hmax : ¬Div ((p : ℤ)^(b+1)) X := by
    intro h
    have hmem : b+1 ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (div_index_le hp hx h)), h⟩
    exact (Nat.not_succ_le_self b) (S.le_max' _ hmem)
  obtain ⟨Z,hZ⟩ := hb
  have he : j - (j-b) = b := by omega
  refine ⟨j-b, Z, Nat.sub_le _ _, ?_, by rw [he, hZ], by rw [he]; exact hmax, ?_⟩
  · have hpz : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
    apply mul_left_cancel₀ (pow_ne_zero (b*2) hpz)
    rw [hZ, Mat.det_scale, ← pow_mul] at hx
    rw [hx, ← pow_add, show b*2 + 2*(j-b) = 2*j by omega]
  · have hpr : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have heq : (p : ℝ)^j = (p : ℝ)^b * (p : ℝ)^(j-b) := by
      rw [← pow_add, Nat.add_sub_of_le hbj]
    rw [hZ, heq]
    ext <;> simp [mul_div_mul_left _ _ (pow_ne_zero b hpr)]

end Gap.F

