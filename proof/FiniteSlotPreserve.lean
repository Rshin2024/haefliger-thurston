import FiniteSlotProjection

/-!
# Every homotopy term and every gap piece preserves all tests
-/

noncomputable section
namespace HaefligerThurston.FiniteSlot
open Placement.Linear (Model)
open Placement.Linear.Model Refinement Refinement.Tuples
open Diagram.Grid Trees
open AffinePlot.Stairs (Narrow standard_mesh vector_of_length Built)

variable {n m j k p : ℕ} {M : Model}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {a : List (Weight E)} {A : Action M}
  {F : Set ((slots E M).obj n)} {z : (slots E M).A}

namespace Condition

variable (T : Condition A a)

def validSpan (n : ℕ) := span (slots E M) n T.holds

lemma prism (h : z ∈ T.validSpan n) (k : ℕ) : (combined A).prism k z ∈ T.validSpan (n+1) := by
  apply map_of_span _ h
  rintro _ ⟨x,hx,rfl⟩
  rw [Action.prism_gen]
  apply map_words _ (Action.hom_grade _ _ List.length_ofFn)
  intro l hl
  obtain ⟨v,rfl⟩ := vector_of_length l hl
  rw [Action.render_vector]
  exact span_gen (P:=T.holds) (T.sample hx v)

lemma operate (hf : Frame a F k p) (hz : z ∈ span (slots E M) n (· ∈ F))
    (h : z ∈ T.validSpan n) {w : Script E} (hm : m ≤ p)
    (hw : Built word (valid a (m+1)) j (w n)) :
    run A w ((combined A).subdivision k z) ∈ T.validSpan m := by
  have hp := span_both hz h
  apply map_of_span (f:=(run A w).comp ((combined A).subdivision k)) _ hp
  rintro _ ⟨x,⟨hx,hp⟩,rfl⟩
  rw [AddMonoidHom.comp_apply,Action.subdivision_gen]
  apply map_words (f:=(run A w).comp ((combined A).render x)) _ (collect (standard_mesh n k))
  intro l hl
  obtain ⟨v,rfl⟩ := vector_of_length l hl.1
  rw [AddMonoidHom.comp_apply,Action.render_vector,run_gen]
  apply read_support A hw (fun _ u => u.1)
  intro u hu
  exact span_gen (P:=T.holds)
    (T.apply (valid_vec hu) (hf x hx v hl _ hm u (valid_vec hu)) (T.sample hp v))

end Condition

variable {B : Type} [Fintype B] [Nonempty B] {s : Selectors E B}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma chunk_terms (s : Selectors E B) (i : B) (c : n < Fintype.card B) :
    Built word (valid s.weights (n+1)) (Selectors.width B n)
      ((s.chunk i).op _ (AffinePlot.Stairs.ordered n)) :=
  (s.chunk_width i c List.length_ofFn).enlarge (fun _ h => h.2)

theorem Law.preserve (T : Law A s.weights) (hf : Frame s.weights F k (n+1))
    (c : n < Fintype.card B) (hz : z ∈ span (slots E M) n (· ∈ F)) (h : z ∈ T.kernel n) :
    Trees.hom A s k z ∈ T.kernel (n+1) ∧ ∀ i, Trees.part A s i k z ∈ T.kernel n := by
  refine ⟨AddSubgroup.sub_mem _ ?_ (T.prism h k),fun i => ?_⟩
  · exact T.operate hf hz h (w:=fun n => Diagram.Grid.prism s.weights _ (AffinePlot.Stairs.ordered n))
      le_rfl (prism_terms s n)
  exact T.operate hf hz h (w:=fun n => (s.chunk i).op _ (AffinePlot.Stairs.ordered n))
    (Nat.le_succ n) (chunk_terms s i c)

theorem Condition.preserve (T : Condition A s.weights) (hf : Frame s.weights F k (n+1))
    (c : n < Fintype.card B) (hz : z ∈ span (slots E M) n (· ∈ F)) (h : z ∈ T.validSpan n) :
    Trees.hom A s k z ∈ T.validSpan (n+1) ∧ ∀ i, Trees.part A s i k z ∈ T.validSpan n := by
  refine ⟨AddSubgroup.sub_mem _ ?_ (T.prism h k),fun i => ?_⟩
  · exact T.operate hf hz h (w:=fun n => Diagram.Grid.prism s.weights _ (AffinePlot.Stairs.ordered n))
      le_rfl (prism_terms s n)
  exact T.operate hf hz h (w:=fun n => (s.chunk i).op _ (AffinePlot.Stairs.ordered n))
    (Nat.le_succ n) (chunk_terms s i c)

end HaefligerThurston.FiniteSlot
