import Range.AExtendLayer
import FiniteCritical.PackSeries

/-! Uniform bounds for derivatives through a prescribed order on one finite layer.
The enlarged balls are disjoint, so the bound does not depend on the number of slots. -/

noncomputable section
namespace HTRange.A.Layer
open FiniteTransport Metric
open scoped ContDiff

variable {p n d B k r : ℕ} {g : Grid p n d B} {H C W : ℝ}

def ProfileBound (n r : ℕ) (C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ j : ℕ, j ≤ r → ∀ z, ‖iteratedFDeriv ℝ j (profile n) z‖ ≤ C

lemma profile_bound (n r : ℕ) : ∃ C : ℝ, ProfileBound n r C := by
  have hb (j : Fin (r+1)) : ∃ b : ℝ, ∀ z, ‖iteratedFDeriv ℝ j.val (profile n) z‖ ≤ b :=
    ((profile n).hasCompactSupport.iteratedFDeriv j.val).exists_bound_of_continuous
      (((profile n).contDiff (n := j.val)).continuous_iteratedFDeriv le_rfl)
  choose b hb using hb
  obtain ⟨a,ha⟩ := (Set.finite_range b).bddAbove
  refine ⟨max 0 a, le_max_left _ _, fun j hj z => ?_⟩
  let i : Fin (r+1) := ⟨j, Nat.lt_succ_of_le hj⟩
  exact (hb i z).trans ((ha (Set.mem_range_self i)).trans (le_max_right _ _))

lemma window_bound (hc : ProfileBound n r C) (c : E n) {R : ℝ} (hR : 0 < R)
    (j : ℕ) (hj : j ≤ r) (z : E n) :
    ‖iteratedFDeriv ℝ j (window c R) z‖ ≤ R⁻¹ ^ j * C := by
  unfold window
  rw [iteratedFDeriv_comp_sub (f := fun y => profile n (R⁻¹ • y)),
    iteratedFDeriv_comp_const_smul R⁻¹ ((profile n).contDiff (n := j)),
    norm_smul, Real.norm_of_nonneg (pow_nonneg (inv_nonneg.mpr hR.le) j)]
  exact mul_le_mul_of_nonneg_left (hc.2 j hj _) (pow_nonneg (inv_nonneg.mpr hR.le) j)

variable (L : Layer g H k) (f : Addr p → E n)

lemma term_bound (hc : ProfileBound n r C) {i : Addr p} (hi : i ∈ L.reps)
    (hw : ‖f i‖ ≤ W) (j : ℕ) (hj : j ≤ r) (z : E n) :
    ‖iteratedFDeriv ℝ j (L.term f i) z‖ ≤ C * W * ((g.q^(k+1))⁻¹)^r := by
  have hr := L.radius_pos i hi
  have hq := pow_pos g.pos (k+1)
  have hu : 1 ≤ (g.q^(k+1))⁻¹ := (one_le_inv₀ hq).mpr (pow_le_one₀ g.pos.le g.small.le)
  have hp : (L.R i)⁻¹ ^ j ≤ ((g.q^(k+1))⁻¹)^r :=
    (pow_le_pow_left₀ (inv_nonneg.mpr hr.le) (inv_anti₀ hq (L.scale i hi)) j).trans
      (pow_le_pow_right₀ hu hj)
  unfold term
  rw [iteratedFDeriv_smul_const_apply (window_smooth _ _ j).contDiffAt]
  apply (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans
  rw [ContinuousLinearMap.norm_smulRight_apply, ContinuousLinearMap.norm_id, one_mul]
  have hwin := (window_bound hc (g.center i) hr j hj z).trans
    (mul_le_mul_of_nonneg_right hp hc.1)
  exact (mul_le_mul hw hwin (norm_nonneg _) ((norm_nonneg _).trans hw)).trans_eq (by ring)

lemma term_jet_off {i : Addr p} (hi : i ∈ L.reps) (j : ℕ) {z : E n}
    (hz : 4 * L.R i < dist z (g.center i)) :
    iteratedFDeriv ℝ j (L.term f i) z = 0 := by
  have hs : Function.support (L.term f i) ⊆ closedBall (g.center i) (4 * L.R i) := by
    intro y hy
    apply mem_closedBall.mpr
    by_contra! h
    exact hy (by rw [term, window_zero (L.radius_pos i hi) h, zero_smul])
  by_contra h
  have h' : z ∈ Function.support (iteratedFDeriv ℝ j (L.term f i)) := h
  exact hz.not_ge (mem_closedBall.mp
    (closure_minimal hs isClosed_closedBall (support_iteratedFDeriv_subset j h')))

lemma interp_bound (hc : ProfileBound n r C) (hw : 0 ≤ W)
    (hf : ∀ a, Legal B a → ‖f a‖ ≤ W) :
    Critical.Pack.Size r (C * W * ((g.q^(k+1))⁻¹)^r) (L.interp f) := by
  intro j hj z
  unfold interp
  rw [iteratedFDeriv_fun_sum_apply (f := L.term f)
    (fun i _ => (L.term_smooth f i j).contDiffAt)]
  by_cases h : ∃ i ∈ L.reps, dist z (g.center i) ≤ 4 * L.R i
  · obtain ⟨i,hi,hz⟩ := h
    rw [Finset.sum_eq_single_of_mem i hi]
    · exact L.term_bound f hc hi (hf i (L.legal i hi)) j hj z
    · intro b hb hne
      exact L.term_jet_off f hb j (L.other_far hi hb hne hz)
  · rw [Finset.sum_eq_zero (fun i hi => L.term_jet_off f hi j
      (lt_of_not_ge (fun hz => h ⟨i,hi,hz⟩))), norm_zero]
    exact mul_nonneg (mul_nonneg hc.1 hw)
      (pow_nonneg (inv_nonneg.mpr (pow_pos g.pos _).le) _)

end HTRange.A.Layer
