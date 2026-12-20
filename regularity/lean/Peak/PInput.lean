import Peak.PAnalytic
import Peak.FTotal
import Peak.LFormLip
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Uniform control of the inputs of a probe packet under a change of actor and mask. -/
namespace Peak.P
open Metric Filter

private theorem input_small (A : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, A * (wh n)⁻¹ ≤ ε := by
  have hw : Tendsto wh atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
  filter_upwards [hw.eventually (eventually_ge_atTop (A / ε))] with n hn
  have hp : 0 < wh n := by unfold wh; positivity
  rw [← div_eq_mul_inv, div_le_iff₀ hp, mul_comm]
  exact (div_le_iff₀ he).mp hn

private theorem input_eval {d : Shape} {n : ℕ} {t : Tone d} (ht : Valid n t)
    (i : Fin d.p) {v w : E d} (h : wh n ^ 11 * dist v w ≤ (wh n)⁻¹) :
    |t.eval i v - t.eval i w| ≤ 4 * (wh n)⁻¹ := by
  have hp : 0 < wh n := by unfold wh; positivity
  by_cases hi : i = t.color
  · simp only [Tone.eval, ite_eq_left hi]
    refine (Real.abs_cos_sub_cos_le _ _).trans ?_
    have hρ := (pow_nonneg hp.le 10).trans ht.low
    rw [add_sub_add_right_eq_sub, ← mul_sub, ← inner_sub_right, abs_mul, abs_of_nonneg hρ]
    have inner_le : |inner ℝ t.θ (v - w)| ≤ dist v w := by
      simpa only [ht.unit, one_mul, dist_eq_norm] using abs_real_inner_le_norm t.θ (v-w)
    refine (mul_le_mul ht.high inner_le (abs_nonneg _) (by positivity)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h (by norm_num)
  · simp only [Tone.eval, ite_eq_right hi, sub_self, abs_zero]
    positivity

theorem input_close (d : Shape) : InputClose d := by
  intro x r β a L C J ε _hr _hβ _ha hL hC he
  obtain ⟨K, hK, mask_lip⟩ := form_lip d C L hC hL
  refine ⟨ε / 2, half_pos he, ?_⟩
  filter_upwards [input_small L he, input_small K (half_pos he), input_small 4 he]
    with n smallL smallK small4
  intro G hG g g' W W' hg _hg' _hW hW' hclose hmask t ht q i y hy
  have hyR : y ∈ closedBall (0 : E d) (radius x r C) := by
    refine mem_closedBall.mpr ((mem_closedBall.mp hy).trans ?_)
    unfold core radius
    linarith only [hC]
  have hgR : g y ∈ closedBall (0 : E d) (radius x r C) := by
    have hd : dist (g y) y ≤ C := by
      rw [dist_eq_norm]
      exact (hg.1.size y).value
    refine mem_closedBall.mpr ((dist_triangle _ y _).trans
      ((add_le_add hd (mem_closedBall.mp hy)).trans_eq ?_))
    unfold core radius
    ring
  obtain ⟨hd, hD⟩ := hclose y hyR
  have h1 : 1 ≤ wh n := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hp := zero_lt_one.trans_le h1
  have hs : wh n ^ 11 * dist (g y) (g' y) ≤ (wh n)⁻¹ := by
    refine (mul_le_mul_of_nonneg_left hd (pow_nonneg hp.le 11)).trans_eq ?_
    rw [pow_succ (wh n) 11, mul_inv_rev, mul_left_comm,
      mul_inv_cancel₀ (pow_ne_zero _ hp.ne'), mul_one]
  refine ⟨?_, ?_, (input_eval ht i hs).trans small4, hD.trans ?_⟩
  · apply (hG.bump_lip q _ _).trans
    rw [mul_assoc]
    apply le_trans _ smallL
    apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans hL)
    exact (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ h1 (by decide : 8 ≤ 11)) dist_nonneg).trans hs
  · have left := hmask t.band ht.idx (g y) hgR
    have right := mask_lip hG.total_lip hW' t.band ht.idx (g y) (g' y)
    rw [mul_assoc] at right
    have le := right.trans ((mul_le_mul_of_nonneg_left hs (zero_le_one.trans hK)).trans smallK)
    exact (abs_sub_le _ (W' t.band (g y)) _).trans
      ((add_le_add left le).trans_eq (add_halves ε))
  · refine (inv_anti₀ hp (le_self_pow₀ h1 (by decide : 6 ≠ 0))).trans ?_
    exact (le_mul_of_one_le_left (inv_nonneg.mpr hp.le) (by norm_num : (1:ℝ) ≤ 4)).trans small4

end Peak.P
