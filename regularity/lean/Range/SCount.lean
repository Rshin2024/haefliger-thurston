import Range.SExpand
import Range.SHitFacet
import Range.SCut
import Range.SOrigin

/-! # The exact scalar incidence of the infinite telescope at each interior tuple -/
noncomputable section
namespace HTRange.S
open FiniteOrderTools.Refinement.Tuples
open scoped Classical

variable {p B : ℕ}

def weight (s : Cell p B (p+1)) : ℤ :=
  coeff (List.ofFn s.V) (W B p)

def vertices (t : Cell p B p) (a : Addr p) : Fin (p+1) → Addr p :=
  fun j => join B a (t.V j)

def incident (hB : 0 < B) (s : Cell p B (p+1)) (i : Fin (p+2))
    (t : Cell p B p) (a : Addr p) : Prop :=
  s.facet hB i = t ∧ a ∈ (s.facetArrow hB i).map '' s.val.slots

def incidence (hB : 0 < B) (t : Cell p B p) (a : Addr p) : ℤ :=
  ∑ s : Cell p B (p+1), ∑ i : Fin (p+2),
    if incident hB s i t a then (-1:ℤ)^i.val * weight s else 0

theorem slots_iff {k : ℕ} (s : Cell p B k) (x : Addr p) :
    (Legal B x ∧ ∀ j, Legal B (join B x (s.V j))) ↔ x ∈ s.val.slots := by
  rcases s with ⟨s,rfl⟩
  rfl


theorem facet_origin_iff (hB : 0 < B) (s : Cell p B (p+1)) (i : Fin (p+2))
    (t : Cell p B p) (a : Addr p) (hs : weight s ≠ 0)
    (ht : ¬ Outside B (List.ofFn (vertices t a))) :
    (∃ x : Addr p, x.1 < (vertices t a 0).1+1 ∧
      InteriorAddr B x ∧ Hit B s.V i (vertices t a) x) ↔
      incident hB s i t a := by
  rw [hit_iff (W_cell_legal s hs) i ht]
  simp only [slots_iff]
  exact hit_iff_facet s t hB i a

theorem facet_count (hB : 0 < B) (s : Cell p B (p+1)) (i : Fin (p+2))
    (t : Cell p B p) (a : Addr p)
    (ht : ¬ Outside B (List.ofFn (vertices t a))) :
    (∑ m ∈ Finset.range ((vertices t a 0).1 + 1), ∑ x : Fin p → Fin (B^m),
      if Hit B s.V i (vertices t a) (origin m x)
      then (-1:ℤ)^i.val * weight s else 0) =
      if incident hB s i t a then (-1:ℤ)^i.val * weight s else 0 := by
  rw [sum_origin _ _ _ (fun _ _ hx hy => Hit.unique hB hx hy)]
  by_cases hs : weight s = 0
  · simp [hs]
  · rw [facet_origin_iff hB s i t a hs ht]

end HTRange.S

