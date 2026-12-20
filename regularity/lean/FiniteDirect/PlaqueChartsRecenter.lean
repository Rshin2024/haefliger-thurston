import FiniteDirect.Order
import FiniteDirect.PlaqueChartsBoxes
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Recenter an unnormalized transverse chart at any point of its source. -/
noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteTransport.Plaque
open Filter
open scoped Topology ContDiff

variable {k n : ℕ} {T : Data n k} {φ ψ : ChartMap n k}
  {a : Δ k} {x : E n} {I : Set (Δ k)} {B : Set (E n)}

/-- A transverse translation centers the chart without changing its transport. -/
lemma ChartBox.recenter (b : ChartBox T φ ψ I B) (hp : (a,x) ∈ b.chart.source) :
    ChartAt T a x := by
  obtain ⟨W,ow,dφ,dψ,hw⟩ := b.smooth
  have ha : a ∈ I := hp.1.1
  have hx : x ∈ B := hp.1.2
  have hz : φ (a.val,x) ∈ B := hp.2.2
  let d := x - φ (a.val,x)
  let shift : Parameters k × E n → Parameters k × E n := fun q => (q.1,q.2 - d)
  have ds : ContDiff ℝ FiniteDirect.order shift := contDiff_fst.prodMk (contDiff_snd.sub contDiff_const)
  have ex : x - d = φ (a.val,x) := sub_sub_cancel _ _
  have ez : φ (a.val,x) + d = x := by rw [add_comm]; exact sub_add_cancel _ _
  refine ⟨fun p => φ p + d,ψ ∘ shift,?_,?_,?_,?_⟩
  · refine ⟨W ∩ shift ⁻¹' W,ow.inter (ow.preimage ds.continuous),
      ⟨hw a ha x hx,?_⟩,(dφ.mono Set.inter_subset_left).add contDiffOn_const,
      dψ.comp ds.contDiffOn (fun _ h => h.2)⟩
    change (a.val,x - d) ∈ W
    rw [ex]
    exact hw a ha _ hz
  · refine ⟨ez,?_⟩
    change ψ (a.val,x - d) = x
    rw [ex]
    exact (b.inverse a ha x hx).2
  · have hv : {p : Δ k × E n | p.2 - d ∈ B} ∈ 𝓝 (a,x) :=
      (continuous_snd.sub continuous_const).continuousAt.preimage_mem_nhds
        (b.open_fiber.mem_nhds (show x - d ∈ B by rwa [ex]))
    filter_upwards [(b.open_base.prod b.open_fiber).mem_nhds
      (show (a,x) ∈ I ×ˢ B from ⟨ha,hx⟩),hv] with p hq hy
    change φ (p.1.val,ψ (p.1.val,p.2 - d)) + d = p.2 ∧
      ψ (p.1.val,φ (p.1.val,p.2) + d - d) = p.2
    rw [(b.inverse p.1 hq.1 (p.2 - d) hy).1,sub_add_cancel,add_sub_cancel_right]
    exact ⟨rfl,(b.inverse p.1 hq.1 p.2 hq.2).2⟩
  · filter_upwards [(b.open_base.prod (b.open_base.prod b.open_fiber)).mem_nhds
      (show (a,a,x) ∈ I ×ˢ I ×ˢ B from ⟨ha,ha,hx⟩)] with p hq
    change T p.1 p.2.1 p.2.2 = ψ (p.2.1.val,φ (p.1.val,p.2.2) + d - d)
    rw [add_sub_cancel_right]
    exact b.transport p.1 p.2.1 hq.1 hq.2.1 p.2.2 hq.2.2

/-- Centering the transverse coordinate is immaterial for existence. -/
lemma chartAt_iff_box (T : Data n k) (a : Δ k) (x : E n) :
    ChartAt T a x ↔ ∃ φ ψ I B, ∃ b : ChartBox T φ ψ I B, (a,x) ∈ b.chart.source := by
  constructor
  · rintro ⟨φ,ψ,h⟩
    obtain ⟨I,B,b,hp,_⟩ := h.neighborhood
    exact ⟨φ,ψ,I,B,b,hp⟩
  · rintro ⟨_,_,_,_,b,hp⟩
    exact b.recenter hp

theorem isOpen_chartAt (T : Data n k) :
    IsOpen {p : Δ k × E n | ChartAt T p.1 p.2} := by
  refine isOpen_iff_mem_nhds.mpr ?_
  intro p hp
  obtain ⟨φ,ψ,I,B,b,hb⟩ := (chartAt_iff_box T p.1 p.2).mp hp
  exact mem_of_superset (b.chart.open_source.mem_nhds hb) (fun _ h => b.recenter h)

end FiniteTransport.Plaque
