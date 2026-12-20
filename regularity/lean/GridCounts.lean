import GridPieceWidth

/-! Counting the normalization section and all faces. -/
noncomputable section
namespace HaefligerThurston.Diagram.Grid
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open HaefligerThurston.AffinePlot.Stairs
variable {X Y V Ω : Type} {n m k : ℕ}

def ofSize (n : ℕ) (l : List X) := l.length = n

lemma occurrences (x : X) (l : List X) :
    Built word (ofSize (l.length+1)) (2^l.length) (normalize X (word (x::l))) := by
  induction l generalizing x with
  | nil =>
    rw [List.length_nil,pow_zero,on_word,differences]
    exact .atom rfl
  | cons y l ih =>
    rw [List.length_cons,pow_succ,mul_two,on_pair,sub_eq_add_neg]
    have u (z : X) : Built word (ofSize (l.length+1+1)) (2^l.length)
        (prepend z (normalize X (word (y::l)))) :=
      (ih y).prepend_word z (fun _ h => congrArg Nat.succ h)
    exact (u x).add (u y).neg

lemma raw_width {l : List X} (e : l.length=n+1) :
    Built word (ofSize (n+1)) (2^n) (raw X (simplex l)) := by
  cases l with
  | nil => simp at e
  | cons x l =>
    have h : l.length = n := Nat.succ.inj e
    subst n
    rw [raw_cons]; exact occurrences x l

lemma faces_width (l : List X) : Built word (Face l) l.length (faces l) := by
  induction l with
  | nil => exact .zero
  | cons x l ih =>
    rw [List.length_cons,add_comm,faces_cons,sub_eq_add_neg]
    exact (Built.atom (.drop _ _)).add (ih.prepend_word x (fun _ h => Face.keep x h)).neg

namespace Selectors
variable {B : Type} [Fintype B] [Nonempty B] (s : Selectors Ω B)

lemma controlled_piece (i : B) (c : n < Fintype.card B) {l : List X} (v : l.length=n+1) :
    Built word (s.portion i n) (2^n * width B n)
      ((s.chunk i).op X (raw X (simplex l))) :=
  (raw_width v).substitute _ (fun _ h => s.chunk_width i c h)

def cost (B : Type) [Fintype B] : ℕ → ℕ
  | 0 => 0
  | n+1 => 1 + width B n + (n+1) * cost B n

lemma increment {l : List X} (e : l.length = n+1) :
    Built word (valid s.weights (n+1)) (1 + width B n) (difference s.weights X (word l)) := by
  rw [difference,AddMonoidHom.sub_apply,reindex_word,sub_eq_add_neg]
  refine Built.add (.atom ⟨by rw [List.length_map,e],?_⟩)
    ((s.typed_grid (cuts B) e).enlarge (fun _ h => h.2)).neg
  intro u hu
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp hu
  exact fixed_tree _ _

end Selectors
end HaefligerThurston.Diagram.Grid
