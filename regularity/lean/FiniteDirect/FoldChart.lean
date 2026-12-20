import FiniteDirect.Order
import FiniteDirect.FoldRelation
import FiniteDirect.FrameInverse

/-! From a finite-order first integral with invertible spatial differential
to a chart for the two-endpoint relation. -/
noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteTransport.Box.Fold
open Plaque Filter Set
open FiniteOrderTools.FiniteGerms (Chart)
open FiniteOrderTools.FiniteGerms.Front (unit_of_injective chart_of_unit)
open scoped Topology ContDiff

variable {n k : ℕ} {p : Spot n k} {φ ψ : ChartMap n k} {T : Data n k}

def slice (φ : ChartMap n k) (s : Δ k) (x : E n) := φ (s.val,x)

structure Regular (φ : ChartMap n k) (p : Spot n k) : Prop where
  smooth : ∀ᶠ z in 𝓝 (lift p), ContDiffAt ℝ FiniteDirect.order φ z
  invert : IsUnit (fderiv ℝ (slice φ p.1) p.2)

lemma Regular.of_chart (h : ChartData T p.1 p.2 φ ψ) : Regular φ p := by
  obtain ⟨W,ho,hx,hf,hg⟩ := h.smooth
  refine ⟨?_,?_⟩
  · filter_upwards [ho.mem_nhds hx] with z hz
    exact hf.contDiffAt (ho.mem_nhds hz)
  have hc : ContDiff ℝ FiniteDirect.order (fun z : E n => (p.1.val,z)) :=
    contDiff_const.prodMk contDiff_id
  have ha : DifferentiableAt ℝ (slice φ p.1) p.2 :=
    ((hf.contDiffAt (ho.mem_nhds hx)).comp p.2 hc.contDiffAt).differentiableAt (by simp)
  have hb : DifferentiableAt ℝ (slice ψ p.1) p.2 :=
    ((hg.contDiffAt (ho.mem_nhds hx)).comp p.2 hc.contDiffAt).differentiableAt (by simp)
  have he : slice ψ p.1 ∘ slice φ p.1 =ᶠ[𝓝 p.2] id :=
    (((continuous_const (y := p.1)).prodMk continuous_id).continuousAt.eventually h.inverse).mono
      fun _ e => e.2
  have hud : DifferentiableAt ℝ (slice ψ p.1) (slice φ p.1 p.2) := by
    rw [show slice φ p.1 p.2 = p.2 from h.center.1]
    exact hb
  have e := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ hud ha, fderiv_id] at e
  apply unit_of_injective
  intro u v hv
  calc
    u = _ := (DFunLike.congr_fun e u).symm
    _ = _ := congrArg (fderiv ℝ (slice ψ p.1) (slice φ p.1 p.2)) hv
    _ = v := DFunLike.congr_fun e v

def centered (p : Spot n k) (φ : ChartMap n k) (z : Whole n k) :=
  φ z + (p.2 - φ (lift p))

def pair (p : Spot n k) (φ : ChartMap n k) (z : Whole n k) :=
  (z.1,centered p φ z)

omit [FiniteDirect.Regularity] in
lemma pair_center (p : Spot n k) (φ : ChartMap n k) : pair p φ (lift p) = lift p := by
  rw [pair,centered,add_sub_cancel]
  rfl

lemma Regular.pair_chart (h : Regular φ p) :
    ∃ c : Chart (Whole n k), lift p ∈ c.map.source ∧
      (c.map : Whole n k → Whole n k) = pair p φ := by
  have hp : ∀ᶠ z in 𝓝 (lift p), ContDiffAt ℝ FiniteDirect.order (pair p φ) z :=
    h.smooth.mono fun _ hz => contDiffAt_fst.prodMk (hz.add contDiffAt_const)
  apply chart_of_unit hp
  apply unit_of_injective
  let L := fderiv ℝ (pair p φ) (lift p)
  have hd : HasFDerivAt (pair p φ) L (lift p) :=
    (hp.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
  have hf (v : Whole n k) : (L v).1 = v.1 :=
    DFunLike.congr_fun (hd.fst.unique hasFDerivAt_fst) v
  have hs := hd.snd.comp p.2 (f := fun z => (p.1.val,z))
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) p.1.val p.2)
  have hc : ContDiffAt ℝ FiniteDirect.order (slice φ p.1) p.2 :=
    h.smooth.self_of_nhds.comp p.2 (f := fun z => (p.1.val,z))
      (contDiffAt_const.prodMk contDiffAt_id)
  have he (v : E n) : (L (0,v)).2 = fderiv ℝ (slice φ p.1) p.2 v :=
    DFunLike.congr_fun (hs.unique
      ((hc.differentiableAt (by simp)).hasFDerivAt.add_const (p.2 - φ (lift p)))) v
  apply (injective_iff_map_eq_zero L).mpr
  rintro ⟨B,v⟩ hv
  have hb : B = 0 := (hf (B,v)).symm.trans (congrArg Prod.fst hv)
  subst B
  have hz := he v
  rw [hv,Prod.snd_zero] at hz
  obtain ⟨a,ha⟩ := h.invert
  rw [←ha] at hz
  exact Prod.ext rfl ((ContinuousLinearEquiv.ofUnit a).injective
    (hz.symm.trans (map_zero a.val).symm))

theorem Regular.chart (h : Regular φ p) : ∃ U, ChartAt U p.1 p.2 ∧ Reads U φ p := by
  obtain ⟨c,hs,e⟩ := h.pair_chart
  have h0 : c.map (lift p) = lift p := by rw [e,pair_center]
  have ht := c.map.map_source hs
  rw [h0] at ht
  let W := c.map.source ∩ c.map.target
  let f := centered p φ
  let g : ChartMap n k := fun z => (c.map.symm z).2
  let U : Data n k := fun s t z => g (t.val, f (s.val,z))
  have hd : ChartData U p.1 p.2 f g := by
    refine ⟨⟨W,c.map.open_source.inter c.map.open_target,⟨hs,ht⟩,?_,?_⟩,
      ⟨?_,?_⟩,?_,Eventually.of_forall fun _ => rfl⟩
    · have hm := c.smooth
      rw [e] at hm
      exact (contDiffOn_snd.comp hm (mapsTo_univ _ _)).mono inter_subset_left
    · exact (contDiffOn_snd.comp c.back (mapsTo_univ _ _)).mono inter_subset_right
    · exact congrArg Prod.snd ((congrFun e (lift p)).symm.trans h0)
    · have hi := c.map.left_inv hs
      rw [h0] at hi
      exact congrArg Prod.snd hi
    have ho : IsOpen W := c.map.open_source.inter c.map.open_target
    filter_upwards [lift_cont.continuousAt.eventually
      (ho.eventually_mem (show lift p ∈ W from ⟨hs,ht⟩))] with q hq
    have h₁ := c.map.right_inv hq.2
    have h₂ := c.map.left_inv hq.1
    rw [e] at h₁ h₂
    have hc : (c.map.symm (lift q)).1 = q.1.val := congrArg Prod.fst h₁
    have hc' : (q.1.val,g (lift q)) = c.map.symm (lift q) := Prod.ext hc.symm rfl
    refine ⟨?_,congrArg Prod.snd h₂⟩
    change f (q.1.val,g (lift q)) = _
    rw [hc']
    exact congrArg Prod.snd h₁
  refine ⟨U,⟨f,g,hd⟩,?_⟩
  exact (Reads.of_chart (p := p) hd).mono fun _ hu => hu.trans (add_left_inj _)

end FiniteTransport.Box.Fold
