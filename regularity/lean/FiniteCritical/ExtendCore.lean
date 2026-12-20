import FiniteCritical.OverlapGrid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Zero extension of a finite-order field with decaying boundary jets

The hypotheses on derivatives are imposed only at interior points. Both
the vanishing of the actual exterior derivatives and global regularity
are conclusions. The order-r condition gives continuity at the boundary.
At each lower order it also gives the zero Fréchet derivative there.
-/

noncomputable section
namespace Critical.Extend
open Set Metric Filter
open Critical.Overlap
open scoped Topology

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {E : Set X} {w : X → Y} {r j : ℕ} {x y : X}

/-- A common modulus for the finitely many derivative orders at interior
points. The modulus is allowed to depend on the individual field. -/
def Little (E : Set X) (w : X → Y) (r : ℕ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧
    ∀ x ∈ E, depth E x < δ → ∀ j ≤ r,
      ‖iteratedFDeriv ℝ j w x‖ ≤ η * depth E x ^ (r-j)

/-- All jets of the actual ambient function vanish off E. -/
def ZeroJets (E : Set X) (w : X → Y) (r : ℕ) : Prop :=
  ∀ x, x ∉ E → ∀ j ≤ r, iteratedFDeriv ℝ j w x = 0

theorem little_of_modulus (hE : IsOpen E) (hne : Eᶜ.Nonempty) {ω : ℝ → ℝ}
    (hω : Tendsto ω (𝓝[>] 0) (𝓝 0))
    (h : ∀ x ∈ E, ∀ j ≤ r, ‖iteratedFDeriv ℝ j w x‖ ≤
      depth E x ^ (r-j) * ω (depth E x)) :
    Little E w r := by
  intro η hη
  have ht := hω.eventually (gt_mem_nhds hη)
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhdsWithin_iff.mp ht
  refine ⟨δ,hδ,?_⟩
  intro x hx he j hj
  have ho : 0 < depth E x := (hE.isClosed_compl.notMem_iff_infDist_pos hne).mp
    (by simpa using hx)
  have hu : ω (depth E x) < η := hd ⟨by
    rwa [mem_ball,Real.dist_eq,sub_zero,abs_of_pos ho], ho⟩
  rw [mul_comm η]
  exact (h x hx j hj).trans (mul_le_mul_of_nonneg_left hu.le (pow_nonneg ho.le _))

omit [NormedSpace ℝ X] in
theorem depth_le_dist (hx : x ∉ E) (y : X) : depth E y ≤ dist y x :=
  infDist_le_dist_of_mem hx

/-- One step of the proof at the exterior, without assuming differentiability
or continuity of the jet there. -/
theorem zero_deriv (h : Little E w r) (hj : j < r)
    (hz : ∀ x, x ∉ E → iteratedFDeriv ℝ j w x = 0) (hx : x ∉ E) :
    HasFDerivAt (iteratedFDeriv ℝ j w) (0 : X →L[ℝ] _) x := by
  rw [hasFDerivAt_iff_isLittleO]
  apply Asymptotics.IsLittleO.of_bound
  intro η hη
  obtain ⟨δ,hδ,hd⟩ := h η hη
  filter_upwards [ball_mem_nhds x (lt_min hδ zero_lt_one)] with y hy
  rw [zero_apply,sub_zero,hz x hx,sub_zero,← dist_eq_norm]
  by_cases he : y ∈ E
  · have hu := lt_min_iff.mp (mem_ball.mp hy)
    have h0 := depth_nonneg E y
    have ht := depth_le_dist hx y
    have hp : depth E y ^ (r-j) ≤ depth E y := by
      simpa using pow_le_pow_of_le_one h0 (ht.trans hu.2.le) (show 1 ≤ r-j by omega)
    exact (hd y he (ht.trans_lt hu.1) j hj.le).trans
      (mul_le_mul_of_nonneg_left (hp.trans ht) hη.le)
  · rw [hz y he,norm_zero]
    exact mul_nonneg hη.le dist_nonneg

theorem zero_jets (hout : ∀ x, x ∉ E → w x = 0) (h : Little E w r) :
    ZeroJets E w r := by
  intro x hx j hj
  induction j generalizing x with
  | zero =>
    apply norm_eq_zero.mp
    rw [norm_iteratedFDeriv_zero,hout x hx,norm_zero]
  | succ j ih =>
    have hz (y : X) (hy : y ∉ E) : iteratedFDeriv ℝ j w y = 0 :=
      ih y hy (by omega)
    have hd := (zero_deriv h (show j < r by omega) hz hx).fderiv
    rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, hd]
    ext
    rfl

theorem continuous_exterior (h : Little E w r) (hz : ZeroJets E w r)
    (hj : j ≤ r) (hx : x ∉ E) : ContinuousAt (iteratedFDeriv ℝ j w) x := by
  apply Metric.continuousAt_iff.mpr
  intro ε hε
  obtain ⟨δ,hδ,hd⟩ := h (ε/2) (by positivity)
  refine ⟨min δ 1,lt_min hδ zero_lt_one,?_⟩
  intro y hy
  rw [hz x hx j hj,dist_zero_right]
  by_cases he : y ∈ E
  · have hu := lt_min_iff.mp hy
    have ht := depth_le_dist hx y
    have hp := pow_le_one₀ (depth_nonneg E y) (ht.trans hu.2.le) (n:=r-j)
    exact (hd y he (ht.trans_lt hu.1) j hj).trans_lt
      ((mul_le_of_le_one_right (by positivity) hp).trans_lt (half_lt_self hε))
  · rw [hz y he j hj,norm_zero]
    exact hε

/-- The zero extension theorem used in the exceptional-set decomposition. -/
theorem extend (hE : IsOpen E) (hc : ContDiffOn ℝ r w E)
    (hout : ∀ x, x ∉ E → w x = 0) (h : Little E w r) :
    ContDiff ℝ r w ∧ ZeroJets E w r := by
  have hz := zero_jets hout h
  refine ⟨contDiff_nat_iff_continuous_differentiable.mpr ⟨?_,?_⟩,hz⟩
  · intro j hj
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x ∈ E
    · exact (hc.contDiffAt (hE.mem_nhds hx)).continuousAt_iteratedFDeriv
        (by exact_mod_cast hj)
    · exact continuous_exterior h hz hj hx
  · intro j hj x
    by_cases hx : x ∈ E
    · exact (hc.contDiffAt (hE.mem_nhds hx)).differentiableAt_iteratedFDeriv
        (by exact_mod_cast hj)
    · exact (zero_deriv h hj (fun y hy => hz y hy _ hj.le) hx).differentiableAt

theorem extend_modulus (hE : IsOpen E) (hne : Eᶜ.Nonempty) (hc : ContDiffOn ℝ r w E)
    (hout : ∀ x, x ∉ E → w x = 0) {ω : ℝ → ℝ}
    (hω : Tendsto ω (𝓝[>] 0) (𝓝 0))
    (h : ∀ x ∈ E, ∀ j ≤ r, ‖iteratedFDeriv ℝ j w x‖ ≤
      depth E x ^ (r-j) * ω (depth E x)) :
    ContDiff ℝ r w ∧ ZeroJets E w r :=
  extend hE hc hout (little_of_modulus hE hne hω h)

end Critical.Extend
