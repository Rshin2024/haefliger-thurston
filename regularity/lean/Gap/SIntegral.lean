import Gap.SBase
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Cancellation of the affine parts on at most two root intervals -/
noncomputable section
namespace Gap.S
open MeasureTheory Set

private theorem mem_around {x r R : ℝ} :
    x ∈ Icc (r - R) (r + R) ↔ |x-r| ≤ R := by
  rw [mem_Icc, abs_le]
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith

theorem two_intervals {T : Finset ℝ} {R E : ℝ} (hR : 0 < R) (hE : 0 ≤ E)
    (hc : T.card ≤ 2)
    (sep : ∀ r ∈ T, ∀ s ∈ T, r ≠ s → 2*R < |r-s|)
    (f : ℝ → ℝ) (g : ℝ → ℝ → ℝ)
    (hf : Integrable f) (hg : ∀ r ∈ T, Integrable (g r))
    (hzero : ∀ r ∈ T, (∫ x, g r x) = 0)
    (hs : ∀ x, f x ≠ 0 → ∃ r ∈ T, |x-r| ≤ R)
    (ht : ∀ r ∈ T, ∀ x, g r x ≠ 0 → |x-r| ≤ R)
    (herr : ∀ r ∈ T, ∀ x, |x-r| ≤ R → |f x - g r x| ≤ E) :
    |∫ x, f x| ≤ 4 * R * E := by
  classical
  let J (r : ℝ) := Icc (r-R) (r+R)
  have hm (r : ℝ) : MeasurableSet (J r) := measurableSet_Icc

  have he (x : ℝ) : f x = ∑ r ∈ T, (J r).indicator f x := by
    by_cases h : f x = 0
    · rw [h]
      exact (Finset.sum_eq_zero fun i _ => by simp [Set.indicator, h]).symm
    obtain ⟨r,hr,hx⟩ := hs x h
    rw [Finset.sum_eq_single_of_mem r hr, Set.indicator_of_mem (mem_around.mpr hx)]
    intro s hs hsr
    refine Set.indicator_of_notMem (fun h' => ?_) _
    have hxs : |x-s| ≤ R := mem_around.mp h'
    have hle := abs_sub_le s x r
    rw [abs_sub_comm s x] at hle
    exact (not_le_of_gt (sep s hs r hr hsr)) (by linarith)

  have hm' (r : ℝ) (hr : r ∈ T) : |∫ x, (J r).indicator f x| ≤ 2 * R * E := by
    have hz : (∫ x in J r, g r x) = 0 := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero, hzero r hr]
      intro x hx
      exact of_not_not (fun h => hx (mem_around.mpr (ht r hr x h)))
    rw [integral_indicator (hm r), ← sub_zero (∫ x in J r, f x), ← hz,
      ← integral_sub hf.integrableOn (hg r hr).integrableOn, ← Real.norm_eq_abs]
    have hle : ∀ x ∈ J r, ‖f x - g r x‖ ≤ E := by
      intro x hx
      exact (Real.norm_eq_abs _).le.trans (herr r hr x (mem_around.mp hx))
    refine (norm_setIntegral_le_of_norm_le_const
      (isCompact_Icc.measure_lt_top (μ := volume)) hle).trans_eq ?_
    rw [Real.volume_real_Icc_of_le (by linarith : r-R ≤ r+R)]
    ring

  have het : (∫ x, f x) = ∫ x, ∑ r ∈ T, (J r).indicator f x :=
    integral_congr_ae (Filter.Eventually.of_forall he)
  rw [het, integral_finsetSum _ (f := fun r => (J r).indicator f)
    (fun r _ => hf.indicator (hm r))]
  refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hm')).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hcard : (T.card : ℝ) ≤ 2 := by exact_mod_cast hc
  exact (mul_le_mul_of_nonneg_right hcard (by positivity : 0 ≤ 2*R*E)).trans_eq (by ring)

end Gap.S
