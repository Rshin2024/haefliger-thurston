import Family.SBase
import FiniteCritical.CalculusJacobian

/-! A compact matrix parameter set and a uniform bound for the diagonal angular cost. -/

noncomputable section
namespace HTFamily
open Metric

private theorem sc_trans {d : ℕ} {X : Type} [TopologicalSpace X]
    {A : X → Matrix d} {θ : X → E d} (hA : Continuous A) (hθ : Continuous θ) :
    Continuous (fun x => trans (A x) (θ x)) := by
  apply (PiLp.continuous_toLp 2 (fun _ : I d => ℝ)).comp
  apply continuous_pi
  intro i
  exact hθ.inner (hA.clm_apply (continuous_const (y := basis i)))

private theorem sc_cost {d : ℕ} {X : Type} [TopologicalSpace X]
    {A : X → Matrix d} {θ : X → E d} (hA : Continuous A) (hθ : Continuous θ)
    (hn : ∀ x, trans (A x) (θ x) ≠ 0) :
    Continuous (fun x => sameCost (A x) (θ x)) := by
  have ht := sc_trans hA hθ
  have hu : Continuous (fun x => dual (trans (A x) (θ x))) :=
    ((ht.norm.pow 2).inv₀ (fun x => pow_ne_zero 2 (norm_ne_zero_iff.mpr (hn x)))).smul ht
  have hd : Continuous (fun x => (A x).det) :=
    (Critical.Calculus.det_smooth (E d)).continuous.comp hA
  have ha (a : Ind d) : Continuous (fun x => ampT (A x) (θ x) a) := by
    apply hd.mul
    apply continuous_finsetProd
    intro j _
    exact (PiLp.continuous_apply 2 (fun _ : I d => ℝ) (a j)).comp hu
  exact (continuous_finsetSum _ fun a _ => (ha a).mul (ha a)).sub hd

/-- The lower singular-value tests remain closed without a determinant sign test. -/
theorem s_compact (d : ℕ) [NeZero d] {C : ℝ} (hC : 1 ≤ C) :
    ∃ K : Set (Matrix d), IsCompact K ∧ (∀ A : Matrix d, MatOK C A → A ∈ K) ∧
      Continuous (fun u : ↥K × SDir d => sameCost u.1.val u.2.val) := by
  let := FiniteDimensional.proper ℝ (Matrix d)
  have hpos : 0 < C + 1 := by linarith
  let K := closedBall (0 : Matrix d) (C + 1) ∩
    ⋂ x : SDir d, {A : Matrix d | 1 / (C + 1) ≤ ‖trans A x.val‖}
  have hK : IsCompact K := by
    apply (isCompact_closedBall _ _).inter_right
    apply isClosed_iInter
    intro x
    exact isClosed_le continuous_const
      (sc_trans (continuous_id (X := Matrix d)) (continuous_const (y := x.val))).norm
  refine ⟨K, hK, ?_, ?_⟩
  · intro A hA
    constructor
    · simpa only [mem_closedBall, dist_zero_right] using hA.upper
    · apply Set.mem_iInter.mpr
      intro x
      change 1 / (C + 1) ≤ ‖trans A x.val‖
      rw [div_le_iff₀ hpos, mul_comm]
      simpa only [sDir_unit] using hA.lower x.val
  · apply sc_cost (continuous_subtype_val.comp continuous_fst)
      (continuous_subtype_val.comp continuous_snd)
    intro u hz
    change trans u.1.val u.2.val = 0 at hz
    have h : 1 / (C + 1) ≤ ‖trans u.1.val u.2.val‖ :=
      Set.mem_iInter.mp u.1.property.2 u.2
    rw [hz, norm_zero] at h
    exact (not_le.mpr (one_div_pos.mpr hpos)) h

/-- One diagonal cost bound works for every admissible matrix and direction. -/
theorem s_bound (d : ℕ) [NeZero d] {C : ℝ} (hC : 1 ≤ C) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ A : Matrix d, MatOK C A →
      ∀ x : SDir d, |sameCost A x.val| ≤ B := by
  obtain ⟨K, hK, hm, hc⟩ := s_compact d hC
  let : CompactSpace ↥K := isCompact_iff_compactSpace.mp hK
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max 1 B, le_max_left .., ?_⟩
  intro A hA x
  have h : ‖sameCost A x.val‖ ≤ B := hB (⟨A, hm A hA⟩, x) (Set.mem_univ _)
  rw [Real.norm_eq_abs] at h
  exact h.trans (le_max_right ..)

end HTFamily
