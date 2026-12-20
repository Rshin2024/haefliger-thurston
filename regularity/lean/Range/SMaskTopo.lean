import Range.AContract
import Range.BSplit
import Range.TBase
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.Connected.Clopen

/-! A clopen part of the carrier contains or misses each entire spatial slot. -/
noncomputable section
namespace HTRange.S
open FiniteTransport Metric

variable {p n d B : ℕ} {g : Grid p n d B} {s : Shape p B} {A : Set (E n)}

theorem slot_subset {U : Set (Addr p)} {a : Addr p} (ha : a ∈ U) :
    g.slot a ⊆ g.K U := by
  intro x hx
  exact subset_closure (Set.mem_iUnion₂.mpr ⟨a, ha, hx⟩)

theorem slot_dichotomy (hA : Split (g.K s.slots) A) {a : Addr p} (ha : a ∈ s.slots) :
    g.slot a ⊆ A ∨ Disjoint (g.slot a) A := by
  have hconn : IsPreconnected (g.slot a) :=
    (convex_closedBall (g.center a) (g.rad a)).isPreconnected
  let : PreconnectedSpace (g.slot a) := isPreconnected_iff_preconnectedSpace.mp hconn
  let f : (g.slot a) → (g.K s.slots) := fun x => ⟨x.val, slot_subset ha x.property⟩
  have hf : Continuous f := continuous_subtype_val.subtype_mk _
  have hp : IsClopen (Subtype.val ⁻¹' A : Set (g.slot a)) := hA.clopen.preimage hf
  rcases isClopen_iff.mp hp with he | he
  · right
    apply Set.disjoint_left.mpr
    intro x hx hxA
    have hm : (⟨x,hx⟩ : g.slot a) ∈ Subtype.val ⁻¹' A := hxA
    rw [he] at hm
    exact hm
  · left
    intro x hx
    change (⟨x,hx⟩ : g.slot a) ∈ Subtype.val ⁻¹' A
    rw [he]
    trivial

theorem exists_slot (hA : Split (g.K s.slots) A) (hne : A.Nonempty) :
    ∃ a ∈ s.slots, g.slot a ⊆ A := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨V, hV, he⟩ := isOpen_induced_iff.mp hA.clopen.isOpen
  have hxV : (⟨x,hA.sub hx⟩ : g.K s.slots) ∈ Subtype.val ⁻¹' V := by
    rw [he]
    exact hx
  have hxK : x ∈ closure (⋃ a ∈ s.slots, g.slot a) := hA.sub hx
  obtain ⟨y, hyV, hy⟩ := (_root_.mem_closure_iff.mp hxK) V hV hxV
  obtain ⟨a, ha, hya⟩ := Set.mem_iUnion₂.mp hy
  have hyA : (⟨y,slot_subset ha hya⟩ : g.K s.slots) ∈ Subtype.val ⁻¹' A := by
    rw [← he]
    exact hyV
  exact ⟨a, ha, (slot_dichotomy hA ha).resolve_right fun hd =>
    Set.disjoint_left.mp hd hya hyA⟩

end HTRange.S
