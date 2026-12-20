import FiniteDirect.Order
import FiniteDirect.PlaqueChartsData

/-!
# Constructing transverse charts from local transport

The reference fiber is the fiber over a. Restrict one ambient transport
extension in opposite directions to obtain a pair of smooth maps. The
local composition law applies at the moving intermediate values after
shrinking the neighborhoods by continuity.
-/
noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteTransport.Plaque
open Filter
open scoped Topology ContDiff

variable {k n : ℕ} {a : Δ k} {x : E n} {T : Data n k} {φ ψ : ChartMap n k}

private lemma law_along (h : Local T) {α : Type*} {l : Filter α}
    {s t u : α → Δ k} {y : α → E n}
    (hs : Tendsto s l (𝓝 a)) (ht : Tendsto t l (𝓝 a))
    (hu : Tendsto u l (𝓝 a)) (hy : Tendsto y l (𝓝 x)) :
    ∀ᶠ z in l, T (t z) (u z) (T (s z) (t z) (y z)) = T (s z) (u z) (y z) :=
  (hs.prodMk_nhds (ht.prodMk_nhds (hu.prodMk_nhds hy))).eventually (h.law a x)

private lemma chart_of_slices (h : Local T) {W : Set (Parameters k × E n)}
    (ho : IsOpen W) (hw : (a.val,x) ∈ W) (dφ : ContDiffOn ℝ FiniteDirect.order φ W)
    (dψ : ContDiffOn ℝ FiniteDirect.order ψ W)
    (e : ∀ (s : Δ k) y, (s.val,y) ∈ W →
      φ (s.val,y) = T s a y ∧ ψ (s.val,y) = T a s y) : ChartData T a x φ ψ := by
  have eφ := (e a x hw).1.trans (h.identity a x)
  have eψ := (e a x hw).2.trans (h.identity a x)
  have cφ := dφ.continuousOn.continuousAt (ho.mem_nhds hw)
  have cψ := dψ.continuousOn.continuousAt (ho.mem_nhds hw)
  have at_slice {α : Type} {l : Filter α} {s : α → Δ k} {y : α → E n}
      (hs : Tendsto s l (𝓝 a)) (hy : Tendsto y l (𝓝 x)) :
      ∀ᶠ z in l, φ ((s z).val,y z) = T (s z) a (y z) ∧
        ψ ((s z).val,y z) = T a (s z) (y z) := by
    have hv : Tendsto (fun z => (s z).val) l (𝓝 a.val) :=
      (continuous_subtype_val.tendsto a).comp hs
    exact ((hv.prodMk_nhds hy).eventually (ho.eventually_mem hw)).mono fun _ hz => e _ _ hz
  refine ⟨⟨W,ho,hw,dφ,dψ⟩,⟨eφ,eψ⟩,?_,?_⟩
  · have hp := tendsto_id (α := Δ k × E n) (x := 𝓝 (a,x))
    have hs := hp.fst_nhds
    have hy := hp.snd_nhds
    have ha : Tendsto (fun _ => a) (𝓝 (a,x)) (𝓝 a) := tendsto_const_nhds
    filter_upwards [at_slice hs hy, at_slice hs (tendsto_chartMap cψ eψ hs hy),
      at_slice hs (tendsto_chartMap cφ eφ hs hy), law_along h ha hs ha hy,
      law_along h hs ha hs hy] with p ep el er hl hr
    exact ⟨el.1.trans ((congrArg (T p.1 a) ep.2).trans (hl.trans (h.identity a p.2))),
      er.2.trans ((congrArg (T a p.1) ep.1).trans (hr.trans (h.identity p.1 p.2)))⟩
  · have hp := tendsto_id (α := Δ k × Δ k × E n) (x := 𝓝 (a,a,x))
    have hs := hp.fst_nhds
    have ht := hp.snd_nhds.fst_nhds
    have hy := hp.snd_nhds.snd_nhds
    have ha : Tendsto (fun _ => a) (𝓝 (a,a,x)) (𝓝 a) := tendsto_const_nhds
    filter_upwards [at_slice hs hy, at_slice ht (tendsto_chartMap cφ eφ hs hy),
      law_along h hs ha ht hy] with p ep et hl
    exact (et.2.trans ((congrArg (T a p.2.1) ep.1).trans hl)).symm

/-- Use transport back to the reference fiber to read the transverse
coordinate, and transport out from it to reconstruct the original point. -/
lemma Local.chartAt (h : Local T) (a : Δ k) (x : E n) : ChartAt T a x := by
  obtain ⟨V,hV,G,d,e⟩ := h.smooth a x
  let f : Parameters k × E n → Parameters k × Parameters k × E n :=
    fun p => (p.1,a.val,p.2)
  let g : Parameters k × E n → Parameters k × Parameters k × E n :=
    fun p => (a.val,p.1,p.2)
  have df : ContDiff ℝ FiniteDirect.order f := contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd)
  have dg : ContDiff ℝ FiniteDirect.order g := contDiff_const.prodMk (contDiff_fst.prodMk contDiff_snd)
  let W := interior (f ⁻¹' V ∩ g ⁻¹' V)
  have hw : (a.val,x) ∈ W := mem_interior_iff_mem_nhds.mpr (inter_mem
    (df.continuous.continuousAt.preimage_mem_nhds hV)
    (dg.continuous.continuousAt.preimage_mem_nhds hV))
  have hf : Set.MapsTo f W V := fun _ h => (interior_subset h).1
  have hg : Set.MapsTo g W V := fun _ h => (interior_subset h).2
  exact ⟨G ∘ f,G ∘ g,chart_of_slices h isOpen_interior hw (d.comp df.contDiffOn hf)
    (d.comp dg.contDiffOn hg) fun s y hy => ⟨e s a y (hf hy),e a s y (hg hy)⟩⟩

end FiniteTransport.Plaque
