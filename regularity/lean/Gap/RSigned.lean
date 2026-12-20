import Gap.RBase
import Gap.RDiv

/-! Signed factor pairs for the nonzero off-diagonal product. -/
noncomputable section
namespace Gap.R
open Filter

/-- A positive divisor and a choice of sign determine both integer factors. -/
private theorem signed_pairs (z : ℤ) (hz : z ≠ 0) :
    ∃ T : Finset (ℤ × ℤ), (∀ a b : ℤ, a*b = z → (a,b) ∈ T) ∧
      T.card ≤ 2 * z.natAbs.divisors.card := by
  let pairs (a : ℤ) := (a, z / a)
  let S := z.natAbs.divisors
  refine ⟨S.image (fun j : ℕ => pairs j) ∪ S.image (fun j : ℕ => pairs (-(j : ℤ))), ?_, ?_⟩
  · intro a b hab
    have ha : a ≠ 0 := by
      intro e
      exact hz (by rw [← hab, e, zero_mul])
    have hm : a.natAbs ∈ S := Nat.mem_divisors.mpr
      ⟨⟨b.natAbs, by rw [← hab, Int.natAbs_mul]⟩, by simpa using hz⟩
    have he : pairs a = (a,b) := by
      unfold pairs
      rw [← hab, Int.mul_ediv_cancel_left _ ha]
    rcases Int.natAbs_eq a with h | h
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨a.natAbs, hm, (congrArg pairs h.symm).trans he⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨a.natAbs, hm, (congrArg pairs h.symm).trans he⟩)
  · rw [two_mul]
    exact (Finset.card_union_le _ _).trans
      (Nat.add_le_add Finset.card_image_le Finset.card_image_le)

private theorem div_bound_of
    (h : ∃ C : ℝ, 1 ≤ C ∧ ∀ a : ℕ, 0 < a →
      (a.divisors.card : ℝ)^1604 ≤ C * (a : ℝ)) :
    ∀ᶠ X : ℝ in atTop, DivBound X := by
  obtain ⟨C, hC, hc⟩ := h
  filter_upwards [eventually_ge_atTop (2*C)] with X hX
  have hX1 : 1 ≤ X := by linarith
  have hX0 := zero_le_one.trans hX1
  have hC0 := zero_le_one.trans hC
  intro z hz hsize
  obtain ⟨T, hT, hcard⟩ := signed_pairs z hz
  refine ⟨T, hT, ?_⟩
  have hs : (z.natAbs : ℝ) ≤ X^1604 := by
    rwa [Nat.cast_natAbs, Int.cast_abs]
  have hdiv : (z.natAbs.divisors.card : ℝ) ≤ C * X := by
    apply le_of_pow_le_pow_left₀ (by decide : (1604 : ℕ) ≠ 0) (mul_nonneg hC0 hX0)
    rw [mul_pow]
    exact (hc _ (Int.natAbs_pos.mpr hz)).trans
      (mul_le_mul (le_self_pow₀ hC (by decide)) hs (Nat.cast_nonneg _) (pow_nonneg hC0 _))
  calc
    (T.card : ℝ) ≤ 2 * (z.natAbs.divisors.card : ℝ) := by exact_mod_cast hcard
    _ ≤ 2 * (C*X) := mul_le_mul_of_nonneg_left hdiv zero_le_two
    _ = (2*C)*X := (mul_assoc _ _ _).symm
    _ ≤ X*X := mul_le_mul_of_nonneg_right hX hX0
    _ = X^2 := (sq _).symm
    _ ≤ X^3 := pow_le_pow_right₀ hX1 (by decide)

theorem div_bound : ∀ᶠ X : ℝ in Filter.atTop, DivBound X :=
  div_bound_of (divisor_power 1604)

end Gap.R
