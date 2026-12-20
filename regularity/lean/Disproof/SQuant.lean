import Disproof.SBasis

namespace HTNegative

/-- A finite quantizer on the closed interval, including its right endpoint. -/
theorem probe_quant {R t : ℝ} (hR : 1 ≤ R) (ht : 0 < t) (hu : t ≤ 1) :
    ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ (4 * R) / t ∧
      ∃ q : ℝ → Fin m, ∀ x y : ℝ, |x| ≤ R → |y| ≤ R → q x = q y → |x-y| ≤ t := by
  let f : ℝ → ℕ := fun x => ⌊(x + R) / t⌋₊
  have bin (x : ℝ) (hx : |x| ≤ R) :
      (f x : ℝ) * t ≤ x + R ∧ x + R < ((f x : ℝ) + 1) * t := by
    have h : 0 ≤ x + R := by linarith [(abs_le.mp hx).1]
    exact ⟨(le_div_iff₀ ht).mp (Nat.floor_le (div_nonneg h ht.le)),
      (div_lt_iff₀ ht).mp (Nat.lt_floor_add_one ((x + R) / t))⟩
  have top (x : ℝ) (hx : |x| ≤ R) : f x ≤ f R :=
    Nat.floor_le_floor (div_le_div_of_nonneg_right
      (add_le_add (abs_le.mp hx).2 le_rfl) ht.le)
  let q : ℝ → Fin (f R + 1) := fun x =>
    ⟨min (f x) (f R), Nat.lt_succ_of_le (min_le_right _ _)⟩
  refine ⟨f R + 1, Nat.succ_pos _, ?_, q, ?_⟩
  · have h := (bin R (le_of_eq (abs_of_nonneg (by linarith : 0 ≤ R)))).1
    rw [Nat.cast_add, Nat.cast_one, le_div_iff₀ ht]
    linarith
  · intro x y hx hy he
    have hxy : min (f x) (f R) = min (f y) (f R) := congrArg Fin.val he
    rw [min_eq_left (top x hx), min_eq_left (top y hy)] at hxy
    have bx := bin x hx
    have by' := bin y hy
    rw [hxy] at bx
    exact abs_le.mpr ⟨by linarith [bx.1, by'.2], by linarith [bx.2, by'.1]⟩

end HTNegative
