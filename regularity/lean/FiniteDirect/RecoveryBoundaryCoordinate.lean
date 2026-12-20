import FiniteDirect.RecoveryBoundaryNear

/-!
# The changes of transverse coordinates along the boundary

The frame takes values in the units of the endomorphism algebra.
For the transition arrows continuity is tested in a fixed local sheet,
using the same first-integral identity that yields the full trace.
-/

noncomputable section
namespace FiniteDirect.Recovery.Boundary

open FiniteOrderTools Hur Hur.SphereGlue FiniteGerms FiniteGerms.Front
open FiniteTransport FiniteTransport.Box Filter Set
open scoped Topology ContDiff

variable [FiniteDirect.Regularity] {n k : ℕ} {u : Fin (k+2) → Cell n k}
    {φ ψ : View n k} {x : Edge k}

def domain (u : Fin (k+2) → Cell n k) (φ : View n k) : Set (Edge k) :=
  interior {x | Reads u φ x ∧ IsUnit (fderiv ℝ (coord φ x) 0)}

theorem domain_open (u : Fin (k+2) → Cell n k) (φ : View n k) :
    IsOpen (domain u φ) := isOpen_interior

theorem in_domain (h : x ∈ domain u φ) :
    Reads u φ x ∧ IsUnit (fderiv ℝ (coord φ x) 0) := by
  change x ∈ {y | Reads u φ y ∧ IsUnit (fderiv ℝ (coord φ y) 0)}
  exact interior_subset h

theorem domain_base (d : LocalRead u x) : x ∈ domain u d.φ :=
  mem_interior_iff_mem_nhds.mpr d.nearby

theorem local_coord (hφ : ContDiff ℝ order φ) (h : x ∈ domain u φ) :
    Above.Local (coord φ x) := by
  have hh : ContDiff ℝ order (coord φ x) := hφ.comp (contDiff_const.prodMk contDiff_id)
  exact Above.local_of_unit (Eventually.of_forall fun _ => hh.contDiffAt) (in_domain h).2

theorem coord_joint (hφ : ContDiff ℝ order φ) :
    Continuous (fun p : Edge k × Model n => coord φ p.1 p.2) :=
  hφ.continuous.comp ((continuous_fst.subtype_val.subtype_val).prodMk continuous_snd)

theorem coord_value (hφ : ContDiff ℝ order φ) :
    Continuous (fun x : Edge k => coord φ x 0) :=
  hφ.continuous.comp (continuous_subtype_val.subtype_val.prodMk continuous_const)

theorem coord_linear (hφ : ContDiff ℝ order φ) :
    Continuous (fun x : Edge k => fderiv ℝ (coord φ x) 0) := by
  let F := fun y : Edge k => (y.val.val,(0:Model n))
  let J := ContinuousLinearMap.inr ℝ (Parameters (k+1)) (Model n)
  have hF : Continuous F := continuous_subtype_val.subtype_val.prodMk continuous_const
  have hd := (hφ.continuous_fderiv (by simp)).comp hF
  apply (hd.clm_comp (continuous_const (y:=J))).congr
  intro y
  have he : HasFDerivAt (fun z : Model n => (y.val.val,z)) J 0 :=
    hasFDerivAt_prodMk_right y.val.val 0
  exact ((hφ.differentiable (by simp) (F y)).hasFDerivAt.comp 0
    (f:=fun z => (y.val.val,z)) he).fderiv.symm

theorem tip_continuous (hφ : ContDiff ℝ order φ) (h : x ∈ domain u φ) :
    ContinuousAt (fun y => Above.tip (coord φ y)) x := by
  apply (coord_value hφ).continuousAt.congr_of_eventuallyEq
  filter_upwards [(domain_open u φ).mem_nhds h] with y hy
  exact (local_coord hφ hy).tip_eq

theorem frame_continuous (hφ : ContDiff ℝ order φ) (h : x ∈ domain u φ) :
    ContinuousAt (fun y => derivative (Above.pin (coord φ y))) x := by
  apply (Units.isOpenEmbedding_val (R := Model n →L[ℝ] Model n)).isEmbedding.continuousAt_iff.mpr
  apply (coord_linear hφ).continuousAt.congr_of_eventuallyEq
  filter_upwards [(domain_open u φ).mem_nhds h] with y hy
  exact (local_coord hφ hy).derivative_eq

theorem ratio_continuous (hφ : ContDiff ℝ order φ) (hψ : ContDiff ℝ order ψ)
    (ha : x ∈ domain u φ) (hb : x ∈ domain u ψ) :
    ContinuousAt (fun y => Above.ratio (coord φ y) (coord ψ y)) x := by
  obtain ⟨c,hc,e⟩ := (local_coord hφ ha).ratio_chart (local_coord hψ hb)
  have ht := fixed_change (in_domain ha).1 (in_domain hb).1 c.map e
  rw [nhds_prod_eq] at ht
  apply continuousAt_of_sheet c
  · simp only [Function.comp_def,Above.ratio_start]
    exact tip_continuous hφ ha
  filter_upwards [(domain_open u φ).mem_nhds ha,(domain_open u ψ).mem_nhds hb,ht.curry,
    (coord_value hφ).continuousAt.preimage_mem_nhds (c.map.open_source.mem_nhds hc)]
    with y h₁ h₂ he hs
  have hs' : coord φ y 0 ∈ c.map.source := hs
  have h₀ := (Above.ratio_start (coord φ y) (coord ψ y)).trans (local_coord hφ h₁).tip_eq
  refine ⟨h₀.symm ▸ hs',?_⟩
  exact ((local_coord hφ h₁).ratio_at (local_coord hψ h₂) c hs' he).trans
    (germ_eq.mpr ⟨h₀.symm,EventuallyEq.rfl⟩)

theorem ratio_change (hφ : ContDiff ℝ order φ) (hψ : ContDiff ℝ order ψ)
    (ha : x ∈ domain u φ) (hb : x ∈ domain u ψ)
    (g : Chart (Model n)) (hg : Above.tip (coord φ x) ∈ g.map.source)
    (he : Above.ratio (coord φ x) (coord ψ x) =
      germ g (Above.tip (coord φ x)) hg) :
    ∀ᶠ p : Edge k × Model n in 𝓝 (x,0),
      coord φ p.1 p.2 ∈ g.map.source ∧ g.map (coord φ p.1 p.2) = coord ψ p.1 p.2 := by
  have h₁ := local_coord hφ ha
  have h₂ := local_coord hψ hb
  obtain ⟨c,hc,e⟩ := h₁.ratio_chart h₂
  have he' := (germ_eq.mp ((h₁.ratio_at h₂ c hc e).symm.trans he)).2
  have hq : g.map ∘ coord φ x =ᶠ[𝓝 0] coord ψ x := by
    filter_upwards [h₁.continuous.tendsto.eventually he',e] with z hz hze
    exact hz.symm.trans hze
  have hh : coord φ x 0 ∈ g.map.source := h₁.tip_eq ▸ hg
  filter_upwards [(coord_joint hφ).continuousAt.preimage_mem_nhds
    (x:=(x,0)) (g.map.open_source.mem_nhds hh),
    fixed_change (in_domain ha).1 (in_domain hb).1 _ hq] with p hp heq
  exact ⟨hp,heq⟩

end FiniteDirect.Recovery.Boundary
