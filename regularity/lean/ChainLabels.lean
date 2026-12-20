import ChainDirections

/-! Invariance of the cut chart metadata under deleting one cut
and under taking an inherited edge. -/
noncomputable section
namespace HaefligerThurston.Localize
open Fourier Fourier.Graph Smooth Prefix.Phase Module
open scoped Diagram Classical RealInnerProductSpace
variable {ι I J : Type} [Fintype ι] {n m k p t j a : ℕ}

namespace Label
variable {s u : Label ι p} [DecidableEq ι]

def adjust (s : Label ι p) (i : ι) (b : Cuts p) (l : List (Cuts p)) : Label ι p where
  active := s.active
  axes := s.axes
  reserved := if l=[] then s.reserved else insert i s.reserved
  walls := s.walls ∪ assign i (b::l)
  first := Function.update s.first i b

omit [Fintype ι] in
lemma remaining (i : ι) (b : Cuts p) (l : List (Cuts p)) :
    s.reserved ⊆ (s.adjust i b l).reserved := by
  dsimp only [adjust]
  split
  · exact Finset.Subset.refl _
  · exact Finset.subset_insert _ _

omit [Fintype ι] in
lemma adjust_budget (i : ι) (b : Cuts p) (l : List (Cuts p)) (e : s.budget n) :
    (s.adjust i b l).budget (l.length+n) := by
  dsimp only [budget,adjust] at *
  split
  · omega
  · rename_i h
    have t := List.length_pos_iff.mpr h
    have := Finset.card_insert_le i s.reserved
    omega

lemma change_edge (i : ι) (b : Cuts p) (l : List (Cuts p)) (e : s.Edge u) :
    (s.adjust i b l).Edge (u.adjust i b l) := by
  refine ⟨e.sym,?_,Set.union_subset_union e.included Set.Subset.rfl,?_⟩
  · dsimp only [adjust]
    split
    · exact e.smaller
    · exact Finset.insert_subset_insert _ e.smaller
  · intro j t
    by_cases h : j=i
    · subst j;simp [adjust]
    simp only [adjust,Function.update_of_ne h]
    exact e.fixed j (fun f => t (remaining _ _ _ f))

lemma drop_edge (s : Label ι p) (i : ι) {b c : Cuts p} {l v : List (Cuts p)}
    (e : Refinement.Tuples.Face (b::l) (c::v)) :
    (s.adjust i b l).Edge (s.adjust i c v) := by
  have a : l≠[] := by
    have h := e.length
    simp only [List.length_cons] at h
    intro t
    rw [t,List.length_nil] at h
    omega
  refine ⟨fun _ t => t,?_,?_,?_⟩
  · dsimp only [adjust]
    rw [ite_eq_right a]
    split
    · exact Finset.subset_insert _ _
    · exact Finset.Subset.refl _
  · exact Set.union_subset_union Set.Subset.rfl (fun _ t => ⟨t.1,e.mem t.2⟩)
  · intro j ne
    have t : j ≠ i := by
      rintro rfl
      exact ne (by simp [adjust,a])
    simp [adjust,t]

def Protected (s : Label ι p) (q : Set ι) :=
  ∀ i ∈ q, (i,s.first i) ∈ s.walls

omit [Fintype ι] in
lemma protect_update (i : ι) (b : Cuts p) (l : List (Cuts p)) {q : Set ι}
    (a : s.Protected q) : (s.adjust i b l).Protected (insert i q) := by
  intro j e
  by_cases u : j=i
  · subst j
    right
    simp [assign,adjust]
  left
  simp only [adjust,Function.update_of_ne u]
  exact a j (e.resolve_left u)

end Label
end HaefligerThurston.Localize
