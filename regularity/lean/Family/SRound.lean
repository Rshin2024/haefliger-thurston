import Family.WBase

namespace HTFamily

/-- Replace finite probability weights by a uniform sample, simultaneously for all
tests bounded by B. Centering at the weighted mean accounts for the new denominator. -/
theorem sRound {ι : Type} [Fintype ι] [Nonempty ι] (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) {B ε : ℝ} (hB : 0 < B) (he : 0 < ε) :
    ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω) (x : Ω → ι),
      ∀ v : ι → ℝ, (∀ i, |v i| ≤ B) →
        |avg (fun i => v (x i)) - ∑ i, w i * v i| ≤ ε := by
  classical
  let N : ℝ := (Fintype.card ι : ℝ) * (2 * B) / ε
  have hN : 0 < N := by
    have hc : 0 < Fintype.card ι := Fintype.card_pos
    unfold N
    positivity
  let k (i : ι) : ℕ := ⌈N * w i⌉₊
  let Ω := Σ i, Fin (k i)
  let x : Ω → ι := fun a => a.1
  have hc : (Fintype.card Ω : ℝ) = ∑ i, (k i : ℝ) := by
    simp [Ω, Nat.cast_sum]
  have hmass : N ≤ (Fintype.card Ω : ℝ) := by
    rw [hc]
    calc
      N = ∑ i, N * w i := by rw [← Finset.mul_sum, hs, mul_one]
      _ ≤ _ := Finset.sum_le_sum fun i _ => Nat.le_ceil (N * w i)
  have hpos := hN.trans_le hmass
  have hΩ : Nonempty Ω := Fintype.card_pos_iff.mp (by exact_mod_cast hpos)
  refine ⟨Ω, inferInstance, hΩ, x, ?_⟩
  intro v hv
  let c := ∑ i, w i * v i
  have hmean : |c| ≤ B := by
    calc
      |c| ≤ ∑ i, |w i * v i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, w i * B := by
        apply Finset.sum_le_sum
        intro i _
        rw [abs_mul, abs_of_nonneg (hw i)]
        exact mul_le_mul_of_nonneg_left (hv i) (hw i)
      _ = B := by rw [← Finset.sum_mul, hs, one_mul]
  have hzero : ∑ i, N * w i * (v i - c) = 0 := by
    simp_rw [mul_assoc N, ← Finset.mul_sum, mul_sub, Finset.sum_sub_distrib,
      ← Finset.sum_mul, hs, one_mul]
    exact mul_eq_zero_of_right _ (sub_self c)
  have hsum : (∑ a : Ω, v (x a)) = ∑ i, (k i : ℝ) * v i := by
    simp [Ω, x, Fintype.sum_sigma]
  have hcenter : (∑ a : Ω, v (x a)) - (Fintype.card Ω : ℝ) * c =
      ∑ i, ((k i : ℝ) - N * w i) * (v i - c) := by
    simp_rw [sub_mul, Finset.sum_sub_distrib, hzero, sub_zero, mul_sub,
      Finset.sum_sub_distrib, ← Finset.sum_mul, hc, hsum]
  change |(∑ a : Ω, v (x a)) / (Fintype.card Ω : ℝ) - c| ≤ ε
  rw [div_sub' hpos.ne', abs_div, abs_of_pos hpos, div_le_iff₀ hpos, hcenter]
  calc
    _ ≤ ∑ i, |((k i : ℝ) - N * w i) * (v i - c)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : ι, 2 * B := by
      apply Finset.sum_le_sum
      intro i _
      have hd : 0 ≤ (k i : ℝ) - N * w i := sub_nonneg.mpr (Nat.le_ceil _)
      have hu : (k i : ℝ) - N * w i ≤ 1 :=
        (sub_le_iff_le_add'.mpr (Nat.ceil_lt_add_one (mul_nonneg hN.le (hw i))).le)
      have hv' : |v i - c| ≤ 2 * B := by
        rw [sub_eq_add_neg, two_mul]
        exact (abs_add_le _ _).trans (add_le_add (hv i) (by simpa using hmean))
      rw [abs_mul, abs_of_nonneg hd]
      exact (mul_le_of_le_one_left (abs_nonneg _) hu).trans hv'
    _ = (Fintype.card ι : ℝ) * (2 * B) := by simp
    _ ≤ (Fintype.card Ω : ℝ) * ε := (div_le_iff₀ he).mp hmass
    _ = ε * (Fintype.card Ω : ℝ) := mul_comm _ _

end HTFamily
