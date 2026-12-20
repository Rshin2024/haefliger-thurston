import FiniteDirect.TransportBased
import FiniteDirect.FrameParamInverse

/-!
# Constructing finite-regularity transports from families of permutations

The local inverse with a free ambient parameter recovers the fiberwise
inverse over the simplex by injectivity. No extension of the family by
global permutations beyond the closed simplex is required.
-/
noncomputable section
variable [FiniteDirect.Regularity]

namespace FiniteTransport
open scoped ContDiff Topology
open Filter Set Equiv Metric

variable {n k : ℕ} {p : Δ k → Perm (E n)}

private theorem spatial_unit (h : Joint p)
    (hb : ∀ t, ContDiff ℝ FiniteDirect.order ((p t).symm : E n → E n))
    (t : Δ k) (y : E n) :
    IsUnit (fderiv ℝ (p t) y) := by
  have hd := (((hb t).differentiable (by simp)) (p t y)).hasFDerivAt.comp y
    (((h.spatial t).differentiable (by simp)) y).hasFDerivAt
  have he : (⇑(p t).symm ∘ ⇑(p t)) = id := funext (p t).symm_apply_apply
  rw [he] at hd
  have hu := hd.unique (hasFDerivAt_id (𝕜 := ℝ) y)
  apply FiniteOrderTools.FiniteGerms.Front.unit_of_injective
  intro u v e
  have em := congrArg (fderiv ℝ (p t).symm (p t y)) e
  exact (congrArg (fun L : E n →L[ℝ] E n => L u) hu).symm.trans
    (em.trans (congrArg (fun L : E n →L[ℝ] E n => L v) hu))

/-- Joint regularity of inverse evaluation follows from the local inverse theorem. -/
theorem Joint.inverse (h : Joint p)
    (hb : ∀ t, ContDiff ℝ FiniteDirect.order ((p t).symm : E n → E n)) :
    Joint (fun t => (p t).symm) := by
  intro t x
  let y := (p t).symm x
  obtain ⟨V,hV,F,hF,e⟩ := h t y
  have he : F (t.val,y) = x := (e t _ (mem_of_mem_nhds hV)).trans ((p t).apply_symm_apply _)
  have hs : ∀ᶠ q in 𝓝 (t.val,y), ContDiffAt ℝ FiniteDirect.order F q := by
    exact (eventually_eventually_nhds.mpr
      (show ∀ᶠ q in 𝓝 (t.val,y), q ∈ V from hV)).mono fun _ hq => hF.contDiffAt hq
  have hu : IsUnit (fderiv ℝ (fun z => F (t.val,z)) y) := by
    have he' : (fun z => F (t.val,z)) =ᶠ[𝓝 y] ⇑(p t) := by
      have c : Continuous (fun z : E n => (t.val,z)) := continuous_const.prodMk continuous_id
      filter_upwards [(c.tendsto y).eventually (show ∀ᶠ q in 𝓝 (t.val,y), q ∈ V from hV)]
        with z hz using e t _ hz
    rw [he'.fderiv_eq]
    exact spatial_unit h hb t _
  obtain ⟨G,hG⟩ := FiniteOrderTools.FiniteGerms.Front.inverse_at hs hu
  have hback := hG.back
  have hright := hG.right
  have hcancel := hG.cancel
  rw [he] at hback hright hcancel
  have hc : ContinuousAt (fun q => (q.1,G q)) (t.val,x) :=
    continuousAt_fst.prodMk hback.self_of_nhds.continuousAt
  have hwhere : ∀ᶠ q in 𝓝 (t.val,x), (q.1,G q) ∈ V := by
    apply hc.eventually
    change ∀ᶠ q in 𝓝 (t.val,G (t.val,x)), q ∈ V
    rw [hcancel]
    exact hV
  obtain ⟨W,hW,ho,hx⟩ := _root_.mem_nhds_iff.mp (hback.and (hright.and hwhere))
  refine ⟨W,ho.mem_nhds hx,G,fun _ hz => (hW hz).1.contDiffWithinAt,?_⟩
  intro s z hz
  apply (p s).injective
  exact ((e s _ (hW hz).2.2).symm.trans (hW hz).2.1).trans ((p s).apply_symm_apply z).symm


/-- A based family and the ambient local inverse supply the two-variable transport. -/
theorem Joint.valid_of_inverse (h : Joint p)
    (hs : ∃ R : ℝ, ∀ t, Critical.Shift.Supported (closedBall (0:E n) R) (p t))
    (hi : Joint (fun t => (p t).symm)) : Valid (ofFamily p) := by
  refine ⟨fun t x => (p t).apply_symm_apply x,?_,?_,?_⟩
  · intro a b c x
    simp only [ofFamily_apply, Equiv.symm_apply_apply]
  · obtain ⟨R,hR⟩ := hs
    refine ⟨R,?_⟩
    intro a b x hx
    have hx' : x ∉ closedBall (0:E n) R := by simpa only [mem_closedBall_zero_iff,not_le]
    have he : (p a).symm x = x := (hR a).inv x hx'
    rw [ofFamily_apply,he,hR b x hx']
  intro a b x
  obtain ⟨V,hV,G,hG,e⟩ := hi a x
  obtain ⟨W,hW,F,hF,q⟩ := h b ((p a).symm x)
  let A := fun z : Parameters k × Parameters k × E n => (z.1,z.2.2)
  let B := fun z : Parameters k × Parameters k × E n => (z.2.1,G (A z))
  have hA : ContDiff ℝ FiniteDirect.order A := contDiff_fst.prodMk contDiff_snd.snd
  have hB : ContDiffOn ℝ FiniteDirect.order B (A ⁻¹' V) :=
    contDiffOn_snd.fst.prodMk (hG.comp hA.contDiffOn (fun _ hz => hz))
  have hv : A ⁻¹' V ∈ 𝓝 (a.val,b.val,x) := hA.continuous.continuousAt.preimage_mem_nhds hV
  have hc : ContinuousAt B (a.val,b.val,x) := (hB.contDiffAt hv).continuousAt
  have hw : B ⁻¹' W ∈ 𝓝 (a.val,b.val,x) := by
    apply hc.preimage_mem_nhds
    change W ∈ 𝓝 (b.val,G (a.val,x))
    rw [e a x (mem_of_mem_nhds hV)]
    exact hW
  refine ⟨A ⁻¹' V ∩ B ⁻¹' W,inter_mem hv hw,F ∘ B,
    hF.comp (hB.mono inter_subset_left) (fun _ hz => hz.2),?_⟩
  intro s t y hy
  change F (t.val,G (s.val,y)) = p t ((p s).symm y)
  rw [q t _ hy.2, e s _ hy.1]

theorem Joint.valid_of_back (h : Joint p)
    (hs : ∃ R : ℝ, ∀ t, Critical.Shift.Supported (closedBall (0:E n) R) (p t))
    (hb : ∀ t, ContDiff ℝ FiniteDirect.order ((p t).symm : E n → E n)) :
    Valid (ofFamily p) :=
  h.valid_of_inverse hs (h.inverse hb)

theorem Joint.valid (h : Joint p) (hp : Critical.Component.Family FiniteDirect.order p) :
    Valid (ofFamily p) :=
  h.valid_of_back hp.support hp.back

end FiniteTransport
