import Peak.SBase
import Peak.CMat
import Peak.WBase
import FiniteCritical.CalculusJacobian

/-! A compact parameter set for the angular powers and mixed amplitudes. -/

noncomputable section
namespace Peak
open Metric

private theorem sc_trans {d : Shape} {X : Type} [TopologicalSpace X]
    {A : X → Matrix d} {θ : X → E d} (hA : Continuous A) (hθ : Continuous θ) :
    Continuous (fun x => trans (A x) (θ x)) := by
  apply (PiLp.continuous_toLp 2 (fun _ : I d => ℝ)).comp
  apply continuous_pi
  intro i
  exact hθ.inner (hA.clm_apply (continuous_const (y := basis i)))

private theorem sc_dual {d : Shape} {X : Type} [TopologicalSpace X]
    {A : X → Matrix d} {θ : X → E d} (hA : Continuous A) (hθ : Continuous θ)
    (hn : ∀ x, trans (A x) (θ x) ≠ 0) :
    Continuous (fun x => dual (trans (A x) (θ x))) := by
  have ht := sc_trans hA hθ
  exact ((ht.norm.pow 2).inv₀ (fun x =>
    pow_ne_zero 2 (norm_ne_zero_iff.mpr (hn x)))).smul ht

private theorem sc_domain (d : Shape) {C : ℝ} (hC : 1 ≤ C) :
    ∃ K : Set (Matrix d), IsCompact K ∧ (∀ A : Matrix d, MatOK C A → A ∈ K) ∧
      Continuous (fun u : ↥K × SDir d => dual (trans u.1.val u.2.val)) := by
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
  · apply sc_dual (continuous_subtype_val.comp continuous_fst)
      (continuous_subtype_val.comp continuous_snd)
    intro u hz
    change trans u.1.val u.2.val = 0 at hz
    have h : 1 / (C + 1) ≤ ‖trans u.1.val u.2.val‖ :=
      Set.mem_iInter.mp u.1.property.2 u.2
    rw [hz, norm_zero] at h
    exact (not_le.mpr (one_div_pos.mpr hpos)) h

/-- The angular power is continuous on a compact set containing all admissible matrices. -/
theorem s_compact (d : Shape) {C : ℝ} (hC : 1 ≤ C) :
    ∃ K : Set (Matrix d), IsCompact K ∧ (∀ A : Matrix d, MatOK C A → A ∈ K) ∧
      Continuous (fun u : ↥K × SDir d => sPower u.1.val u.2.val) := by
  obtain ⟨K, hK, hm, hc⟩ := sc_domain d hC
  exact ⟨K, hK, hm, hc.norm.pow d.n⟩

/-- Uniform bound for the mixed inner product of two admissible amplitudes. -/
theorem s_bound (d : Shape) {C : ℝ} (hC : 1 ≤ C) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ A D : Matrix d, MatOK C A → MatOK C D →
      ∀ x : SDir d, |dot (ampT A x.val) (ampT D x.val)| ≤ B := by
  obtain ⟨K, hK, hm, hc⟩ := sc_domain d hC
  let : CompactSpace ↥K := isCompact_iff_compactSpace.mp hK
  have hd : Continuous (fun u : ↥K × SDir d => u.1.val.det) :=
    (Critical.Calculus.det_smooth (E d)).continuous.comp
      (continuous_subtype_val.comp continuous_fst)
  have ha (a : Ind d) : Continuous (fun u : ↥K × SDir d => ampT u.1.val u.2.val a) := by
    apply hd.mul
    apply continuous_finsetProd
    intro j _
    exact (PiLp.continuous_apply 2 (fun _ : I d => ℝ) (a j)).comp hc
  have hdot : Continuous (fun u : (↥K × SDir d) × (↥K × SDir d) =>
      dot (ampT u.1.1.val u.1.2.val) (ampT u.2.1.val u.2.2.val)) :=
    continuous_finsetSum _ fun a _ =>
      ((ha a).comp continuous_fst).mul ((ha a).comp continuous_snd)
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hdot.continuousOn
  refine ⟨max 1 B, le_max_left .., ?_⟩
  intro A D hA hD x
  have h : ‖dot (ampT A x.val) (ampT D x.val)‖ ≤ B :=
    hB ((⟨A, hm A hA⟩, x), (⟨D, hm D hD⟩, x)) (Set.mem_univ _)
  rw [Real.norm_eq_abs] at h
  exact h.trans (le_max_right ..)

end Peak
