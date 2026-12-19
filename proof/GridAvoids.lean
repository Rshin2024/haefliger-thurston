import GridSelectors

/-! A simplex of dimension d with more than d candidate cuts has a
collar on which all its parameter graphs agree. -/
noncomputable section
namespace HaefligerThurston.Diagram.Grid
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open HaefligerThurston.AffinePlot.Stairs
variable {X Y V Ω : Type} {n m k : ℕ}
variable {B : Type} {a : List B}

namespace Selectors
variable (s : Selectors Ω B)

def quiet (i : B) (l : List (Parameter Ω X)) :=
  ∀ u ∈ l, ∀ v ∈ l, ∀ x ∈ s.region i, u x = v x

lemma extend {i : B} {u v : Parameter Ω X} {l : List (Parameter Ω X)}
    (b : s.quiet i (v::l)) (e : ∀ x ∈ s.region i, u x = v x) :
    s.quiet i (u::v::l) := by
  have q (w : Parameter Ω X) (h : w ∈ u::v::l) (x : Ω) (hx : x ∈ s.region i) :
      w x = v x := by
    rcases List.mem_cons.mp h with rfl|hw
    · exact e _ hx
    · exact b _ hw _ (List.mem_cons_self ..) _ hx
  exact fun w h z hz x hx => (q _ h x hx).trans (q _ hz x hx).symm

lemma exceptions {l : List (Parameter Ω X)} (e : l.IsChain (s.one a)) :
    ∃ T : Finset B, T.card ≤ l.length - 1 ∧ ∀ i ∈ a, i ∉ T → s.quiet i l := by
  classical
  induction l with
  | nil => exact ⟨∅,by simp,by simp [quiet]⟩
  | cons u l ih =>
    cases l with
    | nil => exact ⟨∅,by simp,by simp [quiet]⟩
    | cons v l =>
      obtain ⟨⟨j,r⟩,p⟩ := List.isChain_cons_cons.mp e
      obtain ⟨T,h,w⟩ := ih p
      refine ⟨insert j T,(Finset.card_insert_le _ _).trans ?_,?_⟩
      · simp only [List.length_cons] at h ⊢;omega
      intro i hi b
      rw [Finset.mem_insert,not_or] at b
      exact s.extend (w i hi b.2) (r i hi b.1)

theorem avoids [Fintype B] {l : List (Parameter Ω X)} (e : s.separated a n l)
    (u : ∀ i, i ∈ a) (c : n < Fintype.card B) :
    ∃ i : B, s.quiet i l := by
  obtain ⟨T,h,w⟩ := s.exceptions e.2
  rw [e.1,Nat.add_sub_cancel] at h
  obtain ⟨i,hi⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show T.card < (Finset.univ : Finset B).card from h.trans_lt c)
  exact ⟨i,w i (u i) hi.2⟩

end Selectors
end HaefligerThurston.Diagram.Grid
