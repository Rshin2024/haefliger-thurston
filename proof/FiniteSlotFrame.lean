import FiniteSlotRules

/-!
# A single finite support and mesh for all the equations of all rows
-/

noncomputable section
namespace HaefligerThurston.FiniteSlot
open Placement.Linear (Model)
open Placement.Linear.Model Refinement Refinement.Tuples
open Diagram.Grid Trees Filter Set
open AffinePlot.Stairs (Narrow standard_mesh standard vector_of_length Built)
open AffinePlot (Point)
open ThinArray.Slit (pairs pairs_grade)

variable {n m j k p : ℕ} {M : Model}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {a : List (Weight E)} {A : Action M}
  {F : Set ((slots E M).obj n)} {z : (slots E M).A}

def Frame (a : List (Weight E)) (F : Set ((slots E M).obj n)) (k p : ℕ) :=
  ∀ x ∈ F, ∀ v : Fin (n+1) → Point n, Narrow n ((1/2:ℝ)^k) (List.ofFn v) →
    Safe a p (x.1.pull v)

lemma frame [FiniteDimensional ℝ E] (h : ∀ w ∈ a, Good w) (hf : F.Finite) (p : ℕ) :
    ∀ᶠ k : ℕ in atTop, Frame a F k p :=
  (eventually_all_finite hf).mpr (fun x _ => eventually_safe x.1 h p)

lemma Frame.ready (hf : Frame a F k p) (A : Action M) (hz : z ∈ span (slots E M) n (· ∈ F)) :
    (combined A).subdivision k z ∈ Trees.ready a M n p := by
  apply map_of_span _ hz
  rintro _ ⟨x,hx,rfl⟩
  rw [Action.subdivision_gen]
  apply map_words _ (collect (standard_mesh _ _))
  intro l hl
  obtain ⟨v,rfl⟩ := vector_of_length l hl.1
  rw [Action.render_vector]
  exact span_gen (M:=slots E M) (n:=n) (P:=fun y => Safe a p y.1)
    (x:=(combined A).sample x v) (hf x hx v hl)

namespace Law

variable (T : Law A a)

def kernel (n : ℕ) := pairs (slots E M) n T.same

lemma prism (h : z ∈ T.kernel n) (k : ℕ) : (combined A).prism k z ∈ T.kernel (n+1) := by
  apply map_of_span _ h
  rintro _ ⟨x,y,hxy,rfl⟩
  rw [map_sub,Action.prism_gen,Action.prism_gen]
  apply map_words (f:= (combined A).render x - (combined A).render y) _
    (Action.hom_grade _ _ List.length_ofFn)
  intro l hl
  obtain ⟨v,rfl⟩ := vector_of_length l hl
  rw [AddMonoidHom.sub_apply,Action.render_vector,Action.render_vector]
  exact pair_gen (M:=slots E M) (R:=T.same) (T.sample hxy v)

lemma read_pair {x y : (slots E M).obj n} (h : T.same x y)
    (hx : Safe a p x.1) (hy : Safe a p y.1) (hm : m ≤ p)
    {w : Raw (Position E n)} (hw : Built word (valid a (m+1)) j w) :
    read A x w - read A y w ∈ T.kernel m := by
  apply map_words (f:=read A x - read A y) _ (collect hw)
  intro l hl
  obtain ⟨v,rfl⟩ := vector_of_length l hl.1
  rw [AddMonoidHom.sub_apply,read_vector,read_vector]
  have e := valid_vec hl
  exact pair_gen (M:=slots E M) (R:=T.same) (T.apply e (hx _ hm v e) (hy _ hm v e) h)

lemma operate (hf : Frame a F k p) (hz : z ∈ span (slots E M) n (· ∈ F))
    (h : z ∈ T.kernel n) {w : Script E} (hm : m ≤ p)
    (hw : Built word (valid a (m+1)) j (w n)) :
    run A w ((combined A).subdivision k z) ∈ T.kernel m := by
  have hp := restrict_pairs (T.equiv n) hz h
  apply map_of_span (f:=(run A w).comp ((combined A).subdivision k)) _ hp
  rintro _ ⟨x,y,⟨hx,hy,hxy⟩,rfl⟩
  rw [AddMonoidHom.comp_apply,map_sub,Action.subdivision_gen,Action.subdivision_gen]
  apply map_words (f:=(run A w).comp ((combined A).render x - (combined A).render y))
    _ (collect (standard_mesh n k))
  intro l hl
  obtain ⟨v,rfl⟩ := vector_of_length l hl.1
  rw [AddMonoidHom.comp_apply,AddMonoidHom.sub_apply,Action.render_vector,Action.render_vector,
    map_sub,run_gen,run_gen]
  exact T.read_pair (T.sample hxy v) (hf x hx v hl) (hf y hy v hl) hm hw

end Law
end HaefligerThurston.FiniteSlot
