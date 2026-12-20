import Disproof.MDefs
import Mathlib.Analysis.SpecificLimits.Basic

namespace HTNegative.M

lemma small_one {a : ℝ} (h : 0 ≤ a) : Critical.Small 2 1 a (1 : D) := by
  refine ⟨Critical.Shift.Supported.one _, contDiff_id, contDiff_id, ?_⟩
  change FiniteOrderTools.Rapid.Size ((id : E → E) - id) 2 a
  rw [sub_self]
  intro x i _
  simpa only [iteratedFDeriv_zero, Pi.zero_apply, norm_zero] using h

/-- A summable displacement allowance controlling each map and its inverse. -/
theorem budget (δ : ℝ) (hδ : 0 < δ) :
    ∃ (v w : ℕ → ℝ), (∀ i, 0 < v i) ∧ (∀ i, 0 < w i) ∧
      Summable w ∧ (∑' i, w i) ≤ min δ 1 ∧
      ∀ (i : ℕ) (f : D), Critical.Small 2 1 (v i) f →
        Critical.Small 2 1 (w i) f ∧ Critical.Small 2 1 (w i) f⁻¹ := by
  let t := min δ 1
  let c := 2 * Critical.Calculus.cost 2
  let w (i : ℕ) := t / 2 / 2 ^ i
  have ht : 0 < t := lt_min hδ zero_lt_one
  have hc : 1 ≤ c :=
    one_le_mul_of_one_le_of_one_le (by norm_num) (Critical.Calculus.cost_ge 2)
  have hc' : 0 < c := zero_lt_one.trans_le hc
  have hw (i : ℕ) : 0 < w i :=
    div_pos (div_pos ht (by norm_num)) (pow_pos (by norm_num) i)
  have hs : HasSum w t := hasSum_geometric_two' t
  refine ⟨fun i => w i / c, w, fun i => div_pos (hw i) hc', hw, hs.summable,
    hs.tsum_eq.le, ?_⟩
  intro i f hf
  have hi : w i ≤ 1 := by
    have hu : t / 2 ≤ t := div_le_self ht.le (by norm_num)
    exact (div_le_self (div_pos ht (by norm_num)).le (one_le_pow₀ (by norm_num))).trans
      (hu.trans (min_le_right δ 1))
  have he : 2 * Critical.Calculus.cost 2 * (w i / c) = w i :=
    mul_div_cancel₀ _ hc'.ne'
  exact ⟨hf.mono le_rfl (div_le_self (hw i).le hc),
    (hf.inv (he.le.trans hi)).mono le_rfl he.le⟩

end HTNegative.M
