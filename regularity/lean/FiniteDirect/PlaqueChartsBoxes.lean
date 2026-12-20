import FiniteDirect.Order
import FiniteDirect.PlaqueChartsData
import Mathlib.Topology.OpenPartialHomeomorph.Basic

/-!
# Actual chart neighborhoods

Shrink the three germs simultaneously on one product of open sets. The
resulting transverse coordinates give an open partial homeomorphism of the
total space. The domain is shrunk a second time to keep both coordinates
in the common smoothness and inverse domain.
-/
noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteTransport.Plaque
open Filter
open scoped Topology ContDiff

variable {k n : ℕ}

/-- A common product on which the chart equations hold simultaneously. -/
structure ChartBox (T : Data n k) (φ ψ : ChartMap n k) (I : Set (Δ k)) (B : Set (E n)) :
    Prop where
  open_base : IsOpen I
  open_fiber : IsOpen B
  smooth : ∃ W : Set (Parameters k × E n), IsOpen W ∧ ContDiffOn ℝ FiniteDirect.order φ W ∧
    ContDiffOn ℝ FiniteDirect.order ψ W ∧ ∀ (t : Δ k), t ∈ I → ∀ y ∈ B, (t.val,y) ∈ W
  inverse : ∀ (t : Δ k), t ∈ I → ∀ y ∈ B,
    φ (t.val,ψ (t.val,y)) = y ∧ ψ (t.val,φ (t.val,y)) = y
  transport : ∀ (s t : Δ k), s ∈ I → t ∈ I → ∀ y ∈ B, T s t y = ψ (t.val,φ (s.val,y))

variable {T : Data n k} {φ ψ : ChartMap n k} {a : Δ k} {x : E n}
  {I : Set (Δ k)} {B : Set (E n)}

lemma ChartData.box (h : ChartData T a x φ ψ) :
    ∃ I B, a ∈ I ∧ x ∈ B ∧ ChartBox T φ ψ I B := by
  obtain ⟨W,ow,hw,dφ,dψ⟩ := h.smooth
  let j : Δ k × E n → Parameters k × E n := fun p => (p.1.val,p.2)
  have cj : Continuous j := (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  have hw' : j ⁻¹' W ∈ 𝓝 (a,x) := cj.continuousAt.preimage_mem_nhds (ow.mem_nhds hw)
  obtain ⟨I,B,oi,hi,ob,hb,e⟩ := mem_nhds_prod_iff'.mp (inter_mem hw' h.inverse)
  obtain ⟨J,C,oj,hj,oc,hc,f⟩ := mem_nhds_prod_iff'.mp h.transport
  obtain ⟨K,D,ok,hk,od,hd,g⟩ := mem_nhds_prod_iff'.mp (oc.mem_nhds hc)
  refine ⟨I ∩ (J ∩ K),B ∩ D,⟨hi,hj,hk⟩,⟨hb,hd⟩,oi.inter (oj.inter ok),
    ob.inter od,⟨W,ow,dφ,dψ,?_⟩,?_,?_⟩
  · exact fun t ht y hy => (e (show (t,y) ∈ I ×ˢ B from ⟨ht.1,hy.1⟩)).1
  · exact fun t ht y hy => (e (show (t,y) ∈ I ×ˢ B from ⟨ht.1,hy.1⟩)).2
  · exact fun s t hs ht y hy =>
      f (show (s,t,y) ∈ J ×ˢ C from ⟨hs.2.1,g ⟨ht.2.2,hy.2⟩⟩)

/-- Keep the simplex coordinate fixed. -/
def chartLift (φ : ChartMap n k) (p : Δ k × E n) : Δ k × E n := (p.1,φ (p.1.val,p.2))

private lemma continuousOn_chartLift {W : Set (Parameters k × E n)}
    (d : ContDiffOn ℝ FiniteDirect.order φ W) (e : ∀ (t : Δ k), t ∈ I → ∀ y ∈ B, (t.val,y) ∈ W) :
    ContinuousOn (chartLift φ) (I ×ˢ B) :=
  continuous_fst.continuousOn.prodMk (d.continuousOn.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd).continuousOn
    (fun p hp => e p.1 hp.1 p.2 hp.2))

lemma ChartBox.continuousOn (h : ChartBox T φ ψ I B) :
    ContinuousOn (chartLift φ) (I ×ˢ B) ∧ ContinuousOn (chartLift ψ) (I ×ˢ B) := by
  obtain ⟨_,_,dφ,dψ,e⟩ := h.smooth
  exact ⟨continuousOn_chartLift dφ e,continuousOn_chartLift dψ e⟩

lemma ChartBox.left_inv (h : ChartBox T φ ψ I B) {p : Δ k × E n}
    (hp : p ∈ I ×ˢ B) : chartLift ψ (chartLift φ p) = p :=
  Prod.ext rfl (h.inverse p.1 hp.1 p.2 hp.2).2

lemma ChartBox.right_inv (h : ChartBox T φ ψ I B) {p : Δ k × E n}
    (hp : p ∈ I ×ˢ B) : chartLift φ (chartLift ψ p) = p :=
  Prod.ext rfl (h.inverse p.1 hp.1 p.2 hp.2).1

/-- Restrict to points for which the input and the output belong to the box. -/
def ChartBox.chart (h : ChartBox T φ ψ I B) :
    OpenPartialHomeomorph (Δ k × E n) (Δ k × E n) where
  toFun := chartLift φ
  invFun := chartLift ψ
  source := (I ×ˢ B) ∩ chartLift φ ⁻¹' (I ×ˢ B)
  target := (I ×ˢ B) ∩ chartLift ψ ⁻¹' (I ×ˢ B)
  map_source' p hp := ⟨hp.2,show chartLift ψ (chartLift φ p) ∈ I ×ˢ B by
    rw [h.left_inv hp.1]; exact hp.1⟩
  map_target' p hp := ⟨hp.2,show chartLift φ (chartLift ψ p) ∈ I ×ˢ B by
    rw [h.right_inv hp.1]; exact hp.1⟩
  left_inv' _ hp := h.left_inv hp.1
  right_inv' _ hp := h.right_inv hp.1
  continuousOn_toFun := h.continuousOn.1.mono Set.inter_subset_left
  continuousOn_invFun := h.continuousOn.2.mono Set.inter_subset_left
  open_source := h.continuousOn.1.isOpen_inter_preimage (h.open_base.prod h.open_fiber)
    (h.open_base.prod h.open_fiber)
  open_target := h.continuousOn.2.isOpen_inter_preimage (h.open_base.prod h.open_fiber)
    (h.open_base.prod h.open_fiber)

lemma ChartData.neighborhood (h : ChartData T a x φ ψ) :
    ∃ I B, ∃ b : ChartBox T φ ψ I B,
      (a,x) ∈ b.chart.source ∧ (a,x) ∈ b.chart.target ∧ b.chart (a,x) = (a,x) := by
  obtain ⟨I,B,hi,hb,b⟩ := h.box
  have hp : (a,x) ∈ I ×ˢ B := ⟨hi,hb⟩
  have ef : chartLift φ (a,x) = (a,x) := Prod.ext rfl h.center.1
  have eg : chartLift ψ (a,x) = (a,x) := Prod.ext rfl h.center.2
  refine ⟨I,B,b,⟨hp,?_⟩,⟨hp,?_⟩,ef⟩
  · change chartLift φ (a,x) ∈ I ×ˢ B
    rwa [ef]
  · change chartLift ψ (a,x) ∈ I ×ˢ B
    rwa [eg]

end FiniteTransport.Plaque
