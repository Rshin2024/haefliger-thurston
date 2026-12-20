import Gap.RPair
import Gap.RSqrt

/-! A fixed integer trace splits into the zero diagonal difference and
positive differences, where the reciprocal square-root bound is summable. -/
namespace Gap.R

theorem fixed_sum {X N : ℝ} {D : ℕ} (hX : 10 ≤ X) (hd : 1 ≤ D) (hD : (D:ℝ) ≤ X^801)
    (hb : DivBound X) (hs : Scalar X N) (t : ℤ) (S : Finset (Mat ℤ))
    (hg : ∀ Z ∈ S, Good X D Z ∧ Z.b * Z.c ≠ 0 ∧ Z.tr = t) :
    ∑ Z ∈ S, |trc N (Z.normalize D)| ≤ X^407 + X^211 * D := by
  let gap (Z : Mat ℤ) := (Z.a - Z.d).natAbs
  let L := ⌊2 * X * D⌋₊
  have hmem : ∀ Z ∈ S, gap Z ∈ insert 0 (Finset.Icc 1 L) := by
    intro Z hZ
    rcases Nat.eq_zero_or_pos (gap Z) with he | hp
    · exact Finset.mem_insert.mpr (Or.inl he)
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_Icc.mpr
        ⟨hp, Nat.le_floor ((hg Z hZ).1.gap hd)⟩))
  have fiber (l : ℕ) (A : ℝ) (hA : 0 ≤ A)
      (hu : ∀ Z ∈ S, gap Z = l → |trc N (Z.normalize D)| ≤ A) :
      (∑ Z ∈ S with gap Z = l, |trc N (Z.normalize D)|) ≤ X^4 * A := by
    let T := S.filter (fun Z => gap Z = l)
    have hc : (T.card : ℝ) ≤ X^4 := by
      apply pair_card hX hd hD hb t l
      intro Z hZ
      obtain ⟨hz, he⟩ := Finset.mem_filter.mp hZ
      obtain ⟨h, hn, ht⟩ := hg Z hz
      exact ⟨h, hn, ht, he⟩
    calc
      _ ≤ ∑ _Z ∈ T, A := Finset.sum_le_sum fun Z hZ =>
        hu Z (Finset.mem_filter.mp hZ).1 (Finset.mem_filter.mp hZ).2
      _ = (T.card : ℝ) * A := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ X^4 * A := mul_le_mul_of_nonneg_right hc hA
  have hx : 0 < X := lt_of_lt_of_le (by norm_num) hX
  rw [← Finset.sum_fiberwise_of_maps_to (g := gap) hmem, Finset.sum_insert (by simp)]
  refine add_le_add ?_ ((Finset.sum_le_sum ?_).trans (sqrt_sum hX hd))
  · rw [show 407 = 4+403 from rfl, pow_add]
    exact fiber 0 (X^403) (by positivity) (fun Z hZ _ => (hg Z hZ).1.trivial hd hs)
  · intro l hl
    have hl1 : 1 ≤ l := (Finset.mem_Icc.mp hl).1
    refine fiber l _ (by positivity) ?_
    intro Z hZ he
    have hne : Z.a ≠ Z.d := by
      intro e
      simp [gap, e] at he
      omega
    rw [← he]
    exact (hg Z hZ).1.coarse hd hs hne

end Gap.R
