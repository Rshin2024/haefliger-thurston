import Gap.SBase
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Scalar Haar intervals and endpoint conventions -/
noncomputable section
namespace Gap.S
open MeasureTheory Set

theorem haar_meas (N : ℝ) : Measurable (fun z : ℝ × ℝ => haar N z.1 z.2) := by
  unfold haar
  exact Measurable.ite ((measurableSet_le measurable_fst measurable_snd).inter
    (measurableSet_lt measurable_snd (measurable_fst.add measurable_const))) measurable_const
    (Measurable.ite ((measurableSet_le (measurable_fst.add measurable_const) measurable_snd).inter
      (measurableSet_lt measurable_snd (measurable_fst.add measurable_const)))
      measurable_const measurable_const)

theorem haar_bound (N u x : ℝ) : |haar N u x| ≤ Real.sqrt N := by
  unfold haar
  split_ifs <;> simp [abs_of_nonneg (Real.sqrt_nonneg N), Real.sqrt_nonneg]

private lemma haar_half {N : ℝ} (hn : 0 < N) :
    0 ≤ 1 / (2 * N) ∧ 1 / (2 * N) ≤ 1 / N := by
  exact ⟨by positivity, one_div_le_one_div_of_le hn (by linarith)⟩

theorem haar_interval {N u x : ℝ} (hn : 0 < N) (h : haar N u x ≠ 0) :
    u ≤ x ∧ x ≤ u+1/N := by
  obtain ⟨hh, hl⟩ := haar_half hn
  unfold haar at h
  split_ifs at h with h₁ h₂
  · exact ⟨h₁.1, h₁.2.le.trans (by linarith)⟩
  · exact ⟨(le_add_of_nonneg_right hh).trans h₂.1, h₂.2.le⟩
  · exact (h rfl).elim

theorem haar_support {N u x : ℝ} (hn : 0 < N) (h : haar N u x ≠ 0) :
    |u-x| ≤ 1/N := by
  obtain ⟨hl, hr⟩ := haar_interval hn h
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hl)]
  linarith

private theorem haar_dom {N : ℝ} (hn : 0 < N) (x u : ℝ) :
    |haar N u x| ≤ (Icc (x - 1/N) x).indicator (fun _ => Real.sqrt N) u := by
  by_cases h : u ∈ Icc (x - 1/N) x
  · rw [indicator_of_mem h]
    exact haar_bound N u x
  · rw [indicator_of_notMem h]
    have he : haar N u x = 0 := by
      by_contra hu
      obtain ⟨hl, hr⟩ := haar_interval hn hu
      exact h ⟨by linarith, hl⟩
    rw [he, abs_zero]

private theorem haar_box_int (N x : ℝ) :
    Integrable ((Icc (x - 1/N) x).indicator (fun _ => Real.sqrt N)) :=
  (integrableOn_const measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc

theorem haar_int {N : ℝ} (hn : 0 < N) (x : ℝ) :
    Integrable (fun u => haar N u x) := by
  have hm : Measurable (fun u => haar N u x) :=
    (haar_meas N).comp (measurable_id.prodMk measurable_const)
  refine (haar_box_int N x).mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall fun u => ?_)
  rw [Real.norm_eq_abs]
  exact haar_dom hn x u

theorem haar_abs_int {N : ℝ} (hn : 0 < N) (x : ℝ) :
    (∫ u, |haar N u x|) ≤ Real.sqrt N/N := by
  refine (integral_mono (haar_int hn x).abs (haar_box_int N x) (haar_dom hn x)).trans_eq ?_
  rw [integral_indicator_const _ measurableSet_Icc,
    Real.volume_real_Icc_of_le (sub_le_self _ (by positivity)), smul_eq_mul]
  ring

theorem haar_ico (N u : ℝ) :
    haar N u = fun x =>
      (Ico u (u + 1/(2*N))).indicator (fun _ => Real.sqrt N) x -
      (Ico (u + 1/(2*N)) (u + 1/N)).indicator (fun _ => Real.sqrt N) x := by
  funext x
  simp only [haar, indicator, mem_Ico]
  split_ifs with h₁ h₂
  · exact (h₁.2.not_ge h₂.1).elim
  · rw [sub_zero]
  · rw [zero_sub]
  · rw [sub_zero]

theorem haar_int_x {N : ℝ} (hn : 0 < N) (u : ℝ) :
    Integrable (haar N u) := by
  have hm : Measurable (haar N u) :=
    (haar_meas N).comp (measurable_const.prodMk measurable_id)
  have hi : Integrable ((Icc u (u + 1/N)).indicator (fun _ => Real.sqrt N)) :=
    (integrableOn_const measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc
  refine hi.mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs]
  by_cases hx : haar N u x = 0
  · rw [hx, abs_zero]
    exact indicator_nonneg (fun _ _ => Real.sqrt_nonneg _) _
  · rw [indicator_of_mem (show x ∈ Icc u (u+1/N) from haar_interval hn hx)]
    exact haar_bound N u x

theorem haar_zero {N : ℝ} (hn : 0 < N) (u : ℝ) : (∫ x, haar N u x) = 0 := by
  have hi (a b : ℝ) : Integrable ((Ico a b).indicator (fun _ => Real.sqrt N)) :=
    (integrableOn_const measure_Ico_lt_top.ne).integrable_indicator measurableSet_Ico
  obtain ⟨hh, hl⟩ := haar_half hn
  rw [haar_ico, integral_sub (hi _ _) (hi _ _), integral_indicator_const _ measurableSet_Ico,
    integral_indicator_const _ measurableSet_Ico, Real.volume_real_Ico_of_le (le_add_of_nonneg_right hh),
    Real.volume_real_Ico_of_le (by linarith), smul_eq_mul, smul_eq_mul]
  ring

end Gap.S
