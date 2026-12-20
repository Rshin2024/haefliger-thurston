import FiniteDirect.Order
import FiniteDirect.PlaqueBasic

/-!
# Transverse coordinates along a simplex

A chart consists of the transverse coordinate φ and the reconstruction map ψ.
Both are smooth on an open set of the ambient vector space. Inverseness and
the transport formula are identities of germs on the simplex, also at its
corners.
-/
noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteTransport.Plaque
open Filter
open scoped Topology ContDiff

abbrev ChartMap (n k : ℕ) := Parameters k × E n → E n

variable {k n : ℕ}

/-- A centered chart at a point of the total space. Values of φ and ψ outside
the indicated neighborhoods are irrelevant. -/
structure ChartData (T : Data n k) (a : Δ k) (x : E n) (φ ψ : ChartMap n k) : Prop where
  smooth : ∃ W : Set (Parameters k × E n), IsOpen W ∧ (a.val,x) ∈ W ∧
    ContDiffOn ℝ FiniteDirect.order φ W ∧ ContDiffOn ℝ FiniteDirect.order ψ W
  center : φ (a.val,x) = x ∧ ψ (a.val,x) = x
  inverse : ∀ᶠ p : Δ k × E n in 𝓝 (a,x),
    φ (p.1.val, ψ (p.1.val,p.2)) = p.2 ∧ ψ (p.1.val, φ (p.1.val,p.2)) = p.2
  transport : ∀ᶠ p : Δ k × Δ k × E n in 𝓝 (a,a,x),
    T p.1 p.2.1 p.2.2 = ψ (p.2.1.val, φ (p.1.val,p.2.2))

/-- Existence of transverse foliation coordinates at (a,x). -/
def ChartAt (T : Data n k) (a : Δ k) (x : E n) : Prop :=
  ∃ φ ψ : ChartMap n k, ChartData T a x φ ψ

variable {a : Δ k} {x : E n} {T U : Data n k} {φ ψ : ChartMap n k}

lemma ChartData.congr (h : ChartData T a x φ ψ)
    (e : ∀ᶠ p : Δ k × Δ k × E n in 𝓝 (a,a,x),
      T p.1 p.2.1 p.2.2 = U p.1 p.2.1 p.2.2) : ChartData U a x φ ψ := by
  refine ⟨h.smooth,h.center,h.inverse,?_⟩
  filter_upwards [e,h.transport] with p hp ht using hp.symm.trans ht

lemma Agree.charts_iff (h : Agree T U) (a : Δ k) (x : E n) :
    ChartAt T a x ↔ ChartAt U a x := by
  constructor
  · rintro ⟨φ,ψ,d⟩
    exact ⟨φ,ψ,d.congr (h a x)⟩
  · rintro ⟨φ,ψ,d⟩
    exact ⟨φ,ψ,d.congr ((h a x).mono fun _ e => e.symm)⟩

lemma ChartData.identity (h : ChartData T a x φ ψ) : T a a x = x := by
  have e : T a a x = ψ (a.val,φ (a.val,x)) := h.transport.self_of_nhds
  rw [e,h.center.1,h.center.2]

variable {α : Type*} {l : Filter α} {s t : α → Δ k} {y : α → E n}

omit [FiniteDirect.Regularity] in
lemma tendsto_chartMap (hc : ContinuousAt φ (a.val,x)) (e : φ (a.val,x) = x)
    (hs : Tendsto s l (𝓝 a)) (hy : Tendsto y l (𝓝 x)) :
    Tendsto (fun z => φ ((s z).val,y z)) l (𝓝 x) := by
  have hv : Tendsto (fun z => (s z).val) l (𝓝 a.val) :=
    (continuous_subtype_val.tendsto a).comp hs
  have h : Tendsto (fun z => φ ((s z).val,y z)) l (𝓝 (φ (a.val,x))) :=
    hc.tendsto.comp (hv.prodMk_nhds hy)
  rwa [e] at h

lemma ChartData.tendsto_phi (h : ChartData T a x φ ψ)
    (hs : Tendsto s l (𝓝 a)) (hy : Tendsto y l (𝓝 x)) :
    Tendsto (fun z => φ ((s z).val,y z)) l (𝓝 x) := by
  obtain ⟨W,ho,hw,d,_⟩ := h.smooth
  exact tendsto_chartMap (d.continuousOn.continuousAt (ho.mem_nhds hw)) h.center.1 hs hy

lemma ChartData.tendsto_psi (h : ChartData T a x φ ψ)
    (hs : Tendsto s l (𝓝 a)) (hy : Tendsto y l (𝓝 x)) :
    Tendsto (fun z => ψ ((s z).val,y z)) l (𝓝 x) := by
  obtain ⟨W,ho,hw,_,d⟩ := h.smooth
  exact tendsto_chartMap (d.continuousOn.continuousAt (ho.mem_nhds hw)) h.center.2 hs hy

lemma ChartData.inverse_along (h : ChartData T a x φ ψ)
    (hs : Tendsto s l (𝓝 a)) (hy : Tendsto y l (𝓝 x)) :
    ∀ᶠ z in l, φ ((s z).val, ψ ((s z).val,y z)) = y z ∧
               ψ ((s z).val, φ ((s z).val,y z)) = y z :=
  (hs.prodMk_nhds hy).eventually h.inverse

lemma ChartData.transport_along (h : ChartData T a x φ ψ)
    (hs : Tendsto s l (𝓝 a)) (ht : Tendsto t l (𝓝 a)) (hy : Tendsto y l (𝓝 x)) :
    ∀ᶠ z in l, T (s z) (t z) (y z) = ψ ((t z).val,φ ((s z).val,y z)) :=
  (hs.prodMk_nhds (ht.prodMk_nhds hy)).eventually h.transport

end FiniteTransport.Plaque
