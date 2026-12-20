import GridArity

/-! Decompose the subdivision canonically by the collar chosen for
each standard term. Only the sum must commute with boundary. -/
noncomputable section
namespace HaefligerThurston.Diagram.Grid
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open HaefligerThurston.AffinePlot.Stairs
variable {X Y V Ω : Type} {n m k : ℕ}
variable {B : Type} [Fintype B] [Nonempty B]
open scoped Classical
namespace Selectors
variable (s : Selectors Ω B)

def cuts (B : Type) [Fintype B] := (Finset.univ : Finset B).toList

omit [Nonempty B] in
lemma covers (i : B) : i ∈ cuts B := by simp [cuts]

omit [Fintype B] in
def choose (u : List (Parameter Ω X)) :=
  if h : ∃ i, s.quiet i u then h.choose else Classical.arbitrary B

lemma chosen {u : List (Parameter Ω X)} (e : s.separated (cuts B) n u)
    (c : n < Fintype.card B) : s.quiet (s.choose u) u := by
  have h := s.avoids e covers c
  rw [choose,dite_eq_left h]
  exact h.choose_spec

def weights := (cuts B).map s.weight

def pieceAt (i : B) (n : ℕ) :=
  part s.choose i (mesh Ω (Fin n) s.weights (word (whole n)))

def chunk (i : B) : Rule Ω where
  op := arity (s.pieceAt i)
  natural := arity_natural _
  empty X := by
    rw [arity_word,pieceAt,show whole ([] : List X).length = [] by simp [whole],
      mesh_empty,word,part_of]
    split
    · change q _ (reindex _ (word [])) = 0
      rw [reindex_word,List.map_nil];exact simplex_nil
    · rw [map_zero,map_zero]

theorem decompose (z : Raw X) :
    ∑ i, (s.chunk i).op X z = mesh Ω X s.weights z := by
  induction z using FreeAbelianGroup.induction_on with
  | zero => simp
  | neg _ ih => simp only [map_neg,Finset.sum_neg_distrib,ih]
  | add _ _ ih ik => simp only [map_add,Finset.sum_add_distrib,ih,ik]
  | of l =>
    change ∑ i, arity (s.pieceAt i) X (word l) = mesh Ω X s.weights (word l)
    simp only [arity_word,pieceAt,←map_sum,part_sum,mesh_natural,reindex_word,label_whole]

lemma collection {G : Type} [Group G] (E : Evaluation Ω G) (F : Family (model G) X)
    (x : Normal X) :
    ∑ i, (s.chunk i).operate E (Diagram.trace F x) = (top s.weights).operate E (Diagram.trace F x) := by
  simp only [Rule.on_trace,←map_sum,decompose]
  rfl

end Selectors
end HaefligerThurston.Diagram.Grid
