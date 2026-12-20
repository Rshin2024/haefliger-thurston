import FiniteDirect.Order
import FiniteDirect.FoldChart
import Mathlib.Analysis.Normed.Ring.Units

/-! Transversality is open in the base point and the spatial differential
of a change in simplex coordinates. Compactness gives one tolerance. -/
noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteTransport.Box.Fold
open Plaque Filter Set
open scoped Topology ContDiff

variable {n k m : ℕ} {R : Region n} {T : Data n k}

abbrev Tilt (n k : ℕ) := E n →L[ℝ] Parameters k

def tangent (L : Tilt n k) : E n →L[ℝ] Whole n k :=
  (ContinuousLinearMap.inl ℝ (Parameters k) (E n)).comp L +
    ContinuousLinearMap.inr ℝ (Parameters k) (E n)

omit [FiniteDirect.Regularity] in
lemma tangent_apply (L : Tilt n k) (v : E n) : tangent L v = (L v,v) := by
  change (L v + 0,0 + v) = _
  rw [add_zero,zero_add]

omit [FiniteDirect.Regularity] in
lemma continuous_tangent : Continuous (tangent (n := n) (k := k)) :=
  (continuous_const.clm_comp continuous_id).add continuous_const

def Ready (T : Data n k) (p : Spot n k) (L : Tilt n k) : Prop :=
  ∃ φ : ChartMap n k, Reads T φ p ∧ (∀ᶠ z in 𝓝 (lift p), ContDiffAt ℝ FiniteDirect.order φ z) ∧
    IsUnit ((fderiv ℝ φ (lift p)).comp (tangent L))

lemma ready_zero {p : Spot n k} (h : ChartAt T p.1 p.2) :
    Ready T p 0 := by
  obtain ⟨φ,ψ,hφ⟩ := h
  have hg := Regular.of_chart (p := p) hφ
  refine ⟨φ,Reads.of_chart hφ,hg.smooth,?_⟩
  have hz : tangent (0 : Tilt n k) = ContinuousLinearMap.inr ℝ (Parameters k) (E n) := by
    apply ContinuousLinearMap.ext
    intro v
    rw [tangent_apply]
    rfl
  have hd := (hg.smooth.self_of_nhds.differentiableAt (by simp)).hasFDerivAt.comp p.2
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) p.1.val p.2)
  rw [hz]
  exact hd.fderiv ▸ hg.invert

lemma ready_open (T : Data n k) :
    IsOpen {p : Spot n k × Tilt n k | Ready T p.1 p.2} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro p ⟨φ,hr,hs,hu⟩
  have ht : Continuous (fun z : Spot n k × Tilt n k => lift z.1) :=
    lift_cont.comp continuous_fst
  have ha : ContinuousAt
      (fun z : Spot n k × Tilt n k => (fderiv ℝ φ (lift z.1)).comp (tangent z.2)) p :=
    ((hs.self_of_nhds.continuousAt_fderiv (by simp)).comp (f := fun z : Spot n k × Tilt n k => lift z.1) ht.continuousAt).clm_comp
      (continuous_tangent.comp continuous_snd).continuousAt
  filter_upwards [continuous_fst.continuousAt.eventually hr.near,
    ht.continuousAt.eventually hs.eventually_nhds,
    ha.eventually (Units.isOpen.eventually_mem hu)] with q h₁ h₂ h₃
  exact ⟨φ,h₁,h₂,h₃⟩

lemma ready_radius (hK : IsCompact R.K) (ht : Valid R T) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p : Spot n k, p.2 ∈ R.K → ∀ L : Tilt n k, ‖L‖ < δ → Ready T p L := by
  let A : Set (Spot n k) := univ ×ˢ R.K
  have hc : IsCompact A := isCompact_univ.prod hK
  have he : A ×ˢ ({0} : Set (Tilt n k)) ⊆ {p : Spot n k × Tilt n k | Ready T p.1 p.2} := by
    rintro ⟨p,L⟩ ⟨hp,hl⟩
    change L = 0 at hl
    subst L
    exact ready_zero (ht.chart _ _ hp.2)
  obtain ⟨U,V,_,ho,hU,hV,h⟩ :=
    generalized_tube_lemma hc isCompact_singleton (ready_open T) he
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds (hV (mem_singleton 0)))
  exact ⟨δ,hδ,fun p hp L hl => h (show (p,L) ∈ U ×ˢ V from
    ⟨hU ⟨mem_univ _,hp⟩,hd (Metric.mem_ball.mpr (by rwa [dist_zero_right]))⟩)⟩

lemma Ready.chart {p : Spot n m} (A : Whole n m → Parameters k) (hA : ContDiff ℝ FiniteDirect.order A)
    (q : Δ k) (hq : q.val = A (lift p))
    (h : Ready T (q,p.2) (fderiv ℝ (fun z => A (p.1.val,z)) p.2)) :
    ∃ φ, Reads T φ (q,p.2) ∧ Regular (fun z => φ (A z,z.2)) p := by
  obtain ⟨φ,hr,hs,hu⟩ := h
  have eq : lift (q,p.2) = (A (lift p),p.2) := Prod.ext hq rfl
  rw [eq] at hs hu
  refine ⟨φ,hr,?_,?_⟩
  · have he := hA.prodMk (contDiff_snd (𝕜:=ℝ) (n:=FiniteDirect.order))
    exact (he.continuous.continuousAt.eventually hs).mono fun y hy =>
      hy.comp y he.contDiffAt
  let f := fun z : E n => A (p.1.val,z)
  have hf : DifferentiableAt ℝ f p.2 := (hA.differentiable (by simp) _).comp p.2
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) p.1.val p.2).differentiableAt
  have hb : HasFDerivAt (fun z => (f z,z)) (tangent (fderiv ℝ f p.2)) p.2 := by
    have eq' : tangent (fderiv ℝ f p.2) =
        (fderiv ℝ f p.2).prod (ContinuousLinearMap.id ℝ _) :=
      ContinuousLinearMap.ext fun v => tangent_apply _ _
    rw [eq']
    exact hf.hasFDerivAt.prodMk (hasFDerivAt_id _)
  have e := (hs.self_of_nhds.differentiableAt (by simp)).hasFDerivAt.comp (f := fun z => (f z,z)) p.2 hb
  change IsUnit (fderiv ℝ (φ ∘ (fun z => (f z,z))) p.2)
  rw [e.fderiv]
  exact hu

end FiniteTransport.Box.Fold
