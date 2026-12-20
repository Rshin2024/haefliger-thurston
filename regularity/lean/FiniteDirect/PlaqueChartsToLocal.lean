import FiniteDirect.Order
import FiniteDirect.PlaqueChartsData

/-!
# Recovering the transport germ from a transverse chart

Relative neighborhoods of two simplex variables are restrictions of
ambient neighborhoods. The two moving chart arguments may each be kept
in their smoothness domain by a further shrinking.
-/
noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteTransport.Plaque
open Filter
open scoped Topology ContDiff

variable {k n : ℕ} {a : Δ k} {x : E n} {T : Data n k} {φ ψ : ChartMap n k}

/-- Express the relative transport identity on the intersection of the
simplex product with one ambient neighborhood. -/
lemma ChartData.transport_nhds (h : ChartData T a x φ ψ) :
    ∃ V ∈ 𝓝 (a.val,a.val,x), ∀ (s t : Δ k) y, (s.val,t.val,y) ∈ V →
      T s t y = ψ (t.val,φ (s.val,y)) := by
  let j : Δ k × Δ k × E n → Parameters k × Parameters k × E n :=
    Prod.map Subtype.val (Prod.map Subtype.val id)
  have hj : Topology.IsInducing j :=
    Topology.IsInducing.subtypeVal.prodMap (Topology.IsInducing.subtypeVal.prodMap .id)
  have e := h.transport
  rw [hj.nhds_eq_comap (a,a,x)] at e
  obtain ⟨V,hV,he⟩ := mem_comap.mp e
  exact ⟨V,hV,fun s t y hy => he (show (s,t,y) ∈ j ⁻¹' V from hy)⟩

/-- Each endpoint can move in an ambient open set, even at a corner. -/
lemma ChartData.regular (h : ChartData T a x φ ψ) : Regular T a a x := by
  obtain ⟨V,hV,e⟩ := h.transport_nhds
  obtain ⟨W,ho,hw,dφ,dψ⟩ := h.smooth
  let f : Parameters k × Parameters k × E n → Parameters k × E n :=
    fun p => (p.1,p.2.2)
  let g : Parameters k × Parameters k × E n → Parameters k × E n :=
    fun p => (p.2.1,φ (f p))
  have df : ContDiff ℝ FiniteDirect.order f := contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)
  have dg : ContDiffOn ℝ FiniteDirect.order g (f ⁻¹' W) :=
    (contDiff_fst.comp contDiff_snd).contDiffOn.prodMk
      (dφ.comp df.contDiffOn (Set.mapsTo_preimage _ _))
  have hf : f ⁻¹' W ∈ 𝓝 (a.val,a.val,x) :=
    df.continuous.continuousAt.preimage_mem_nhds (ho.mem_nhds hw)
  have hg : g ⁻¹' W ∈ 𝓝 (a.val,a.val,x) := by
    apply (dg.continuousOn.continuousAt hf).preimage_mem_nhds
    apply ho.mem_nhds
    change (a.val,φ (a.val,x)) ∈ W
    rwa [h.center.1]
  refine ⟨V ∩ (f ⁻¹' W ∩ g ⁻¹' W),inter_mem hV (inter_mem hf hg),ψ ∘ g,
    dψ.comp (dg.mono (fun _ hz => hz.2.1)) (fun _ hz => hz.2.2),?_⟩
  exact fun s t y hy => (e s t y hy.1).symm

/-- The intermediate point is allowed to move. The second transport
identity and inverse identity are pulled back along its actual germ. -/
lemma ChartData.flat (h : ChartData T a x φ ψ) :
    ∀ᶠ p : Δ k × Δ k × Δ k × E n in 𝓝 (a,a,a,x),
      Flat T p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  have hp := tendsto_id (α := Δ k × Δ k × Δ k × E n) (x := 𝓝 (a,a,a,x))
  have hs := hp.fst_nhds
  have ht := hp.snd_nhds.fst_nhds
  have hu := hp.snd_nhds.snd_nhds.fst_nhds
  have hy := hp.snd_nhds.snd_nhds.snd_nhds
  have hf := h.tendsto_phi hs hy
  have hg := h.tendsto_psi ht hf
  filter_upwards [h.transport_along hs ht hy,h.transport_along hs hu hy,
    h.transport_along ht hu hg,h.inverse_along ht hf] with p est esu etu ei
  exact (congrArg (T p.2.1 p.2.2.1) est).trans (etu.trans
    ((congrArg (fun z => ψ (p.2.2.1.val,z)) ei.1).trans esu.symm))

lemma local_of_charts (b : Supported T) (h : ∀ a x, ChartAt T a x) : Local T := by
  refine ⟨?_,b,?_,?_⟩
  · intro a x
    obtain ⟨φ,ψ,d⟩ := h a x
    exact d.identity
  · intro a x
    obtain ⟨φ,ψ,d⟩ := h a x
    exact d.regular
  · intro a x
    obtain ⟨φ,ψ,d⟩ := h a x
    exact d.flat

end FiniteTransport.Plaque
