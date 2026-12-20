import FirstOrder.LTemplateData
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Tactic.Linarith

/-! A uniform C¹ cutoff on spacetime. Its inner region contains the time-one
half ball, and the cutoff vanishes outside a compact spacetime region even
when the isotopy parameter ranges over the whole real line. -/

noncomputable section
namespace HTFirst.Local
open FiniteTransport Metric Filter Set
open scoped Topology ContDiff

variable {n : ℕ}

private def bump (n : ℕ) : ContDiffBump (0 : ℝ × E n) :=
  ⟨1/2,1,by norm_num,by norm_num⟩

private def field (v : E n) (p : ℝ × E n) : E n :=
  (bump n (p.1/4,p.2) * p.1) • (p.2-v)

private theorem joint_field (n : ℕ) :
    ContDiff ℝ 1 (fun p : E n × (ℝ × E n) => field p.1 p.2) := by
  have hb : ContDiff ℝ 1 (bump n) := (bump n).contDiff
  have ht : ContDiff ℝ 1 (fun p : E n × (ℝ × E n) => (p.2.1/4,p.2.2)) := by
    simp only [div_eq_mul_inv]
    exact (contDiff_snd.fst.mul contDiff_const).prodMk contDiff_snd.snd
  exact ((hb.comp ht).mul contDiff_snd.fst).smul (contDiff_snd.snd.sub contDiff_fst)

private theorem field_regular (v : E n) : ContDiff ℝ 1 (field v) :=
  (joint_field n).comp (f:=fun p => (v,p)) (contDiff_const.prodMk contDiff_id)

private theorem field_off (v : E n) (t : ℝ) (x : E n) (hx : x ∉ closedBall (0:E n) 1) :
    field v (t,x) = 0 := by
  have h : 1 < ‖x‖ := lt_of_not_ge (fun e => hx (mem_closedBall_zero_iff.mpr e))
  have hz : bump n (t/4,x) = 0 := by
    apply ContDiffBump.zero_of_le_dist
    rw [dist_zero_right, Prod.norm_def]
    exact h.le.trans (le_max_right _ _)
  simp [field,hz]

private theorem field_inner (v : E n) (x : E n) (hx : x ∈ closedBall (0:E n) (1/2)) :
    field v (1,x) = x-v := by
  have he : bump n (1/4,x) = 1 := by
    apply ContDiffBump.one_of_mem_closedBall
    rw [mem_closedBall_zero_iff, Prod.norm_def]
    exact max_le (by change ‖(1:ℝ)/4‖ ≤ 1/2; norm_num) (mem_closedBall_zero_iff.mp hx)
  simp only [field,he,mul_one,one_smul]

private theorem field_outside (v : E n) (p : ℝ × E n) (hp : 4 < ‖p‖) : field v p = 0 := by
  have hz : bump n (p.1/4,p.2) = 0 := by
    apply ContDiffBump.zero_of_le_dist
    rw [dist_zero_right, Prod.norm_def]
    change 1 ≤ max ‖p.1/4‖ ‖p.2‖
    rw [Prod.norm_def, lt_max_iff] at hp
    rcases hp with ht|hx
    · apply le_max_of_le_left
      rw [norm_div, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 4)]
      linarith
    · exact le_max_of_le_right (by linarith)
  rw [field,hz,zero_mul,zero_smul]

/-- Take the derivative in both spacetime variables while keeping the center
parameter fixed. Continuity in the center comes from joint differentiability. -/
private theorem partial_continuous (n : ℕ) :
    Continuous (fun p : E n × (ℝ × E n) => fderiv ℝ (field p.1) p.2) := by
  let F := fun p : E n × (ℝ × E n) => field p.1 p.2
  let L := ContinuousLinearMap.inr ℝ (E n) (ℝ × E n)
  have hF : ContDiff ℝ 1 F := joint_field n
  have he : (fun p : E n × (ℝ × E n) => fderiv ℝ (field p.1) p.2) =
      fun p => (fderiv ℝ F p).comp L := by
    funext p
    exact ((hF.differentiable one_ne_zero p).hasFDerivAt.comp p.2
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) p.1 p.2)).fderiv
  rw [he]
  exact (hF.continuous_fderiv one_ne_zero).clm_comp continuous_const

private theorem field_bound (n : ℕ) : ∃ K : ℝ, 1 ≤ K ∧
    ∀ v : E n, ‖v‖ ≤ 1/4 → Jets (field v) K := by
  let A := closedBall (0 : E n) (1/4)
  let B := closedBall (0 : ℝ × E n) 4
  have hc : IsCompact (A ×ˢ B) := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hF : Continuous (fun p : E n × (ℝ × E n) =>
      (field p.1 p.2, fderiv ℝ (field p.1) p.2)) :=
    (joint_field n).continuous.prodMk (partial_continuous n)
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn hF.continuousOn
  refine ⟨max 1 C, le_max_left _ _,?_⟩
  intro v hv p
  rcases le_or_gt ‖p‖ 4 with hp|hp
  · have h := hC (v,p) ⟨mem_closedBall_zero_iff.mpr hv, mem_closedBall_zero_iff.mpr hp⟩
    rw [Prod.norm_def] at h
    exact max_le_iff.mp (h.trans (le_max_right _ _))
  · have hz : field v =ᶠ[𝓝 p] (fun _ => (0 : E n)) := by
      filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hp)] with q hq
      exact field_outside v q hq
    rw [hz.self_of_nhds,hz.fderiv_eq, fderiv_const_apply, norm_zero,norm_zero]
    exact ⟨zero_le_one.trans (le_max_left _ _),zero_le_one.trans (le_max_left _ _)⟩

/-- A compactly supported spacetime displacement with uniform full derivative
bound for all centers of norm at most a quarter of the unit radius. -/
theorem hat (n : ℕ) : ∃ K : ℝ, 1 ≤ K ∧ Nonempty (Hat n K) := by
  obtain ⟨K,hK,h⟩ := field_bound n
  refine ⟨K,hK,⟨⟨field,field_regular,h,field_off,?_,field_inner⟩⟩⟩
  intro v x
  simp [field]

end HTFirst.Local
