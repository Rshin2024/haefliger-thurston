import VerticalHom

/-! Length and naturality of the normalization operators. -/
noncomputable section
namespace HaefligerThurston.Vertical
open Refinement Refinement.Tuples
open Placement.Linear
open scoped Classical
variable {X Y V : Type} {n m k : ℕ}

abbrev arity (X : Type) (n : ℕ) := words (fun l : List X => l.length=n)

lemma project_arity (l : List X) : projection X (word l) ∈ arity X l.length := by
  induction l with
  | nil => rw [projection_nil];exact word_mem rfl
  | cons x l ih =>
    cases l with
    | nil =>
      rw [projection,Diagram.Grid.on_word,Diagram.Grid.differences];exact word_mem rfl
    | cons y l =>
      rw [projection,Diagram.Grid.on_pair]
      exact AddSubgroup.sub_mem _
        (prepend_words (fun _ e => congrArg Nat.succ e) ih)
        (prepend_words (fun _ e => congrArg Nat.succ e) ih)

lemma project_level {z : Raw X} (e : z ∈ arity X n) :
    projection X z ∈ arity X n := by
  apply map_words _ e
  intro l h
  rw [←h]; exact project_arity _

lemma stage_arity (n : ℕ) (l : List X) :
    stage X n (word l) ∈ arity X (l.length+1) := by
  induction n generalizing l with
  | zero => exact AddSubgroup.zero_mem _
  | succ n ih =>
    cases l with
    | nil => rw [stage_empty];exact AddSubgroup.zero_mem _
    | cons x l =>
      rw [stage_step]
      apply prepend_words
      · exact fun _ a => congrArg Nat.succ a
      apply AddSubgroup.sub_mem (arity X (x::l).length)
      · rw [difference,AddMonoidHom.sub_apply,AddMonoidHom.id_apply]
        exact AddSubgroup.sub_mem _ (word_mem rfl) (project_arity _)
      · apply map_words _ (faces_words _)
        intro t e
        rw [←e.length];exact ih t

lemma prism_level {z : Raw X} (e : z ∈ arity X n) :
    prism X z ∈ arity X (n+1) := by
  apply map_words _ e
  intro l h
  rw [prism_word,←h]
  exact stage_arity _ _

structure Operator (r : ℕ) where
  op : ∀ X : Type, Raw X →+ Raw X
  nil : ∀ X, op X (word []) ∈ arity X 0
  natural : ∀ {X Y : Type} (f : X → Y) z, reindex f (op X z) = op Y (reindex f z)
  shift : ∀ {X : Type} {n : ℕ} {z : Raw X}, z ∈ arity X (n+1) →
    op X z ∈ arity X (n+r+1)

def norm : Operator 0 := ⟨projection,fun _ => project_arity [],projection_map,project_level⟩
def hom : Operator 1 := ⟨prism,fun _ => by rw [prism_empty];exact AddSubgroup.zero_mem _,
  prism_maps,prism_level⟩

end HaefligerThurston.Vertical
