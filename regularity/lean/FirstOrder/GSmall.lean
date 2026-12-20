import FirstOrder.Base
import FiniteDirect.TransportBased

/-! # Uniform spatial derivative control on one transport simplex -/
noncomputable section
namespace HTFirst.Time
open FiniteTransport Filter Set Metric
open scoped Topology ContDiff

variable {n k : ℕ}

/-- Factor transport through a fixed vertex so that both derivatives are
continuous by the one-parameter spatial jet theorem. -/
theorem row_derivative (T : Row n k) :
    Continuous (fun z : (Δ k × Δ k) × E n => fderiv ℝ (T.val z.1.1 z.1.2) z.2) := by
  let o : Δ k := stdSimplex.vertex 0
  have hF : LocalJoint (0+1) (fun b => T.val o b) := T.property.joint o
  have hG : LocalJoint (0+1) (fun a => T.val a o) := T.property.backJoint o
  have hv : Continuous (fun z : (Δ k × Δ k) × E n => T.val z.1.1 o z.2) :=
    hG.value.comp (continuous_fst.fst.prodMk continuous_snd)
  have h₁ : Continuous (fun z : (Δ k × Δ k) × E n =>
      fderiv ℝ (T.val o z.1.2) (T.val z.1.1 o z.2)) :=
    hF.derivative.value.comp (continuous_fst.snd.prodMk hv)
  have h₂ : Continuous (fun z : (Δ k × Δ k) × E n =>
      fderiv ℝ (T.val z.1.1 o) z.2) :=
    hG.derivative.value.comp (continuous_fst.fst.prodMk continuous_snd)
  refine (h₁.clm_comp h₂).congr ?_
  rintro ⟨⟨a,b⟩,x⟩
  have e : T.val a b = (T.val o b) ∘ (T.val a o) :=
    (funext (T.property.composition a o b)).symm
  change (fderiv ℝ (T.val o b) (T.val a o x)).comp (fderiv ℝ (T.val a o) x) =
    fderiv ℝ (T.val a b) x
  rw [e, fderiv_comp x ((hF.regular b).differentiable (by simp) _)
    ((hG.regular a).differentiable (by simp) _)]

/-- Close parameter pairs have uniformly small derivative error on all of space. -/
theorem small_row (T : Row n k) (ε : ℝ) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a b : Δ k, dist a.val b.val < δ →
      ∀ x : E n, ‖fderiv ℝ (T.val a b) x - ContinuousLinearMap.id ℝ (E n)‖ ≤ ε := by
  obtain ⟨R,hR⟩ := T.property.support
  have hu := (isCompact_univ.prod (isCompact_closedBall (0 : E n) R)).uniformContinuousOn_of_continuous
    (row_derivative T).continuousOn
  obtain ⟨δ,hδ,h⟩ := Metric.uniformContinuousOn_iff.mp hu ε he
  refine ⟨δ,hδ,?_⟩
  intro a b hab x
  by_cases hx : x ∈ closedBall (0 : E n) R
  · have hd : dist ((a,b),x) ((b,b),x) < δ := by
      simp only [Prod.dist_eq,dist_self,max_lt_iff]
      exact ⟨⟨hab,hδ⟩,hδ⟩
    have hg := h ((a,b),x) ⟨mem_univ _,hx⟩ ((b,b),x) ⟨mem_univ _,hx⟩ hd
    have hi : T.val b b = id := funext (T.property.identity b)
    change dist (fderiv ℝ (T.val a b) x) (fderiv ℝ (T.val b b) x) < ε at hg
    rw [hi,fderiv_id,dist_eq_norm] at hg
    exact hg.le
  · have hoff : T.val a b =ᶠ[𝓝 x] id := by
      filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hx] with y hy
      exact hR a b y (by simpa only [Set.mem_compl_iff,mem_closedBall_zero_iff,not_le] using hy)
    rw [hoff.fderiv_eq,fderiv_id,sub_self,norm_zero]
    exact he.le

end HTFirst.Time
