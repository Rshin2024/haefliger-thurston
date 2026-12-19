import FiniteSlotAction
import PlaceComplexMap

/-!
# Reading inverse graphs in integral chains

Every admissible tuple gives the full list of its faces, with the same
output as reading the restricted tuple. The finite-tree bounds allow
this equality to be applied termwise to the signed raw grid chains.
-/

noncomputable section
namespace HaefligerThurston.FiniteSlot
open Placement.Linear Placement.Linear.Model
open Refinement Refinement.Tuples Diagram Diagram.Grid
open AffinePlot.Stairs (ordered Built vector_of_length vector_faces)

variable {X : Type} {m n k j : ℕ} {M : Model}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma collect {P : List X → Prop} {z : Raw X} (h : Built word P j z) :
    z ∈ words P := by
  induction h with
  | zero => exact AddSubgroup.zero_mem _
  | atom e => exact word_mem e
  | neg _ a => exact AddSubgroup.neg_mem _ a
  | add _ _ a b => exact AddSubgroup.add_mem _ a b
  | le _ _ a => exact a

namespace Trees

variable (A : Action M) {a : List (Weight E)} {x : (slots E M).obj n}

def read (x : (slots E M).obj n) : Raw (Position E n) →+ (slots E M).A :=
  draw (fun _ v => gen (M:=slots E M) (graph A x v))

lemma read_vector (x : (slots E M).obj n) (v : Fin (m+1) → Position E n) :
    read A x (word (List.ofFn v)) = gen (M:=slots E M) (graph A x v) := draw_vector _ v

lemma read_change (x : (slots E M).obj n) (f : Fin (m+1) → Fin (n+1))
    (z : Raw (Position E m)) :
    read A x (reindex (change E f) z) = read A ((slots E M).pull x f) z := by
  rw [read,read,draw_reindex]
  congr 2
  exact funext fun _ => funext fun v => congrArg (gen (M:=slots E M)) (graph_change A x f v).symm

lemma read_const (x : (slots E M).obj n) :
    read A x (reindex (constant E) (ordered n)) = gen (M:=slots E M) x := by
  rw [ordered,reindex_word,List.map_ofFn,read_vector,graph_const,(slots E M).identity]

lemma read_d_vector {v : Fin (m+1) → Position E n} (h : Applied x.1 v) :
    (slots E M).d (read A x (word (List.ofFn v))) =
      read A x (boundary _ (word (List.ofFn v))) := by
  rw [read_vector,boundary_word]
  cases m with
  | zero =>
    rw [d_vertex,List.ofFn_succ,List.ofFn_zero,faces_cons,faces_nil,map_zero,sub_zero,
      read,draw_empty]
  | succ m =>
    rw [d_succ,vector_faces,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_zsmul,read_vector,graph_pull A x h]
    rfl

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma valid_vec {v : Fin (m+1) → Position E n} (h : valid a (m+1) (List.ofFn v)) :
    ∀ i, v i ∈ trees _ a :=
  fun i => h.2 _ (List.mem_ofFn.mpr ⟨i,rfl⟩)

lemma read_d {z : Raw (Position E n)} (h : Safe a m x.1)
    (hz : Built word (valid a (m+1)) j z) :
    (slots E M).d (read A x z) = read A x (boundary _ z) := by
  apply eq_of_span (f:=(slots E M).d.comp (read A x)) (g:=(read A x).comp (boundary _)) _
    (collect hz)
  rintro _ ⟨l,hl,rfl⟩
  obtain ⟨v,rfl⟩ := vector_of_length l hl.1
  exact read_d_vector A (x:=x) (h _ le_rfl _ (valid_vec hl))

lemma read_support {P : List (Position E n) → Prop} {z : Raw (Position E n)}
    (hz : Built word P j z) {T : AddSubgroup (slots E M).A}
    (hl : ∀ l, P l → l.length = m+1)
    (h : ∀ v : Fin (m+1) → Position E n, P (List.ofFn v) →
      gen (M:=slots E M) (graph A x v) ∈ T) : read A x z ∈ T := by
  apply map_words _ (collect hz)
  intro l he
  obtain ⟨v,rfl⟩ := vector_of_length l (hl _ he)
  rw [read_vector]
  exact h v he

lemma read_block (x : (slots E M).obj n) {z : Raw (Position E n)}
    (hz : Built word (valid a (m+1)) j z) : read A x z ∈ (slots E M).block m :=
  read_support A hz (fun _ h => h.1) (fun _ _ => gen_mem _)

end Trees
end HaefligerThurston.FiniteSlot
