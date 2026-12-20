import FiniteDirect.AffinePlotList
import TransportCore.AssemblyProduct

/-!
# Reading tuple chains in every degree at once

A nonempty ordered list determines a unique finite-ordinal tuple.
The empty list contributes zero to ordinary unaugmented chains.
-/

noncomputable section
namespace FiniteOrderTools.Placement.Linear
open Refinement Refinement.Tuples AffinePlot.Stairs

variable {X Y A B : Type} [AddCommGroup A] [AddCommGroup B] {m n : ℕ}

abbrev Labelled (X A : Type) := ∀ n : ℕ, (Fin (n+1) → X) → A

open scoped Classical in
def decode (F : Labelled X A) (l : List X) :=
  if h : ∃ n : ℕ, ∃ v : Fin (n+1) → X, List.ofFn v = l then
    F h.choose h.choose_spec.choose else 0

def draw (F : Labelled X A) : Raw X →+ A := FreeAbelianGroup.lift (decode F)

lemma draw_word (F : Labelled X A) (l : List X) : draw F (word l) = decode F l :=
  FreeAbelianGroup.lift_apply_of _ _

lemma draw_empty (F : Labelled X A) : draw F (word []) = 0 := by
  classical
  rw [draw_word,decode,dite_eq_right]
  rintro ⟨n,v,hv⟩
  simpa using congrArg List.length hv

omit [AddCommGroup A] in
lemma label_unique (F : Labelled X A) {v : Fin (n+1) → X} {u : Fin (m+1) → X}
    (h : List.ofFn v = List.ofFn u) : F n v = F m u := by
  have e : n = m := by simpa using congrArg List.length h
  subst m
  rw [List.ofFn_injective h]

lemma draw_vector (F : Labelled X A) (v : Fin (n+1) → X) : draw F (word (List.ofFn v)) = F n v := by
  classical
  have h : ∃ m : ℕ, ∃ u : Fin (m+1) → X, List.ofFn u = List.ofFn v := ⟨n,v,rfl⟩
  rw [draw_word,decode,dite_eq_left h]
  exact label_unique F h.choose_spec.choose_spec

lemma by_words (f g : Raw X →+ A) (z : Raw X) (e : f (word []) = g (word []))
    (h : ∀ (n : ℕ) (v : Fin (n+1) → X), f (word (List.ofFn v)) = g (word (List.ofFn v))) :
    f z = g z := by
  induction z using FreeAbelianGroup.induction_on with
  | zero => simp
  | neg _ ih => simp only [map_neg,ih]
  | add _ _ ih ik => simp only [map_add,ih,ik]
  | of l =>
    cases l with
    | nil => exact e
    | cons x xs =>
      obtain ⟨v,hv⟩ := vector_of_length (x::xs) (List.length_cons ..)
      exact hv ▸ h xs.length v

lemma draw_reindex (F : Labelled Y A) (f : X → Y) (z : Raw X) :
    draw F (reindex f z) = draw (fun n v => F n (f ∘ v)) z := by
  apply by_words ((draw F).comp (reindex f)) _ z
  · rw [AddMonoidHom.comp_apply,reindex_word,List.map_nil,draw_empty,draw_empty]
  intro n v
  rw [AddMonoidHom.comp_apply,reindex_word,List.map_ofFn,draw_vector,draw_vector]

lemma draw_target (F : Labelled X A) (φ : A →+ B) (z : Raw X) :
    φ (draw F z) = draw (fun n v => φ (F n v)) z := by
  apply by_words (φ.comp (draw F)) _ z
  · rw [AddMonoidHom.comp_apply,draw_empty,draw_empty,map_zero]
  intro n v
  rw [AddMonoidHom.comp_apply,draw_vector,draw_vector]

lemma draw_boundary (F : Labelled X A) (d : A →+ A)
    (h₀ : ∀ v : Fin 1 → X, d (F 0 v) = 0)
    (hs : ∀ (n : ℕ) (v : Fin (n+2) → X), d (F (n+1) v) =
      ∑ j : Fin (n+2), (-1:ℤ)^j.val • F n (v ∘ j.succAbove))
    (z : Raw X) : d (draw F z) = draw F (boundary X z) := by
  apply by_words (d.comp (draw F)) ((draw F).comp (boundary X)) z
  · rw [AddMonoidHom.comp_apply,draw_empty,map_zero,AddMonoidHom.comp_apply,boundary_word,
      faces_nil,map_zero]
  intro n v
  rw [AddMonoidHom.comp_apply,draw_vector,AddMonoidHom.comp_apply,boundary_word]
  cases n with
  | zero =>
    rw [h₀,List.ofFn_succ,List.ofFn_zero,faces_cons,faces_nil,map_zero,sub_zero,draw_empty]
  | succ n =>
    rw [hs,vector_faces,map_sum]
    simp only [map_zsmul,draw_vector,Function.comp_def]

def level (X : Type) (n : ℕ) := words (fun l : List X => l.length = n+1)

lemma vector_grade (v : Fin (n+1) → X) : word (List.ofFn v) ∈ level X n :=
  word_mem List.length_ofFn

lemma draw_span {T : AddSubgroup A} (F : Labelled X A)
    (h : ∀ v, F n v ∈ T) {z : Raw X} (hz : z ∈ level X n) : draw F z ∈ T := by
  apply map_words _ hz
  intro l hl
  obtain ⟨v,rfl⟩ := vector_of_length l hl
  rw [draw_vector]
  exact h v

end FiniteOrderTools.Placement.Linear
