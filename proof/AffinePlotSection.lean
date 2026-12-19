import AffinePlotDyadic

/-!
# An explicit chain section for normalized tuples

Cone the already normalized boundary at the first vertex. Degenerate
tuples go to zero before taking any quotient. For tuples of length at
most the recursion depth the change is a sum of degeneracies.
-/

noncomputable section
namespace HaefligerThurston.AffinePlot.Stairs
open Refinement Refinement.Tuples

variable {X Y : Type} {n : ℕ}

def adjust (F : Raw X →+ Raw X) : List X → Raw X
  | [] => word []
  | x::xs => prepend x (F (faces (x::xs)))

def sectionRaw (X : Type) : ℕ → Raw X →+ Raw X
  | 0 => liftEmpty X X
  | n+1 => FreeAbelianGroup.lift (adjust (sectionRaw X n))

lemma section_nil (n : ℕ) : sectionRaw X n (word []) = word [] := by
  cases n with
  | zero => exact liftEmpty_nil
  | succ n => exact (FreeAbelianGroup.lift_apply_of (adjust (sectionRaw X n)) []).trans rfl

lemma section_cons (x : X) (xs : List X) (n : ℕ) :
    sectionRaw X (n+1) (word (x::xs)) = prepend x (sectionRaw X n (faces (x::xs))) :=
  FreeAbelianGroup.lift_apply_of (adjust (sectionRaw X n)) _

lemma section_natural (f : X → Y) (n : ℕ) (z : Raw X) :
    reindex f (sectionRaw X n z) = sectionRaw Y n (reindex f z) := by
  induction n generalizing z with
  | zero =>
    induction z using FreeAbelianGroup.induction_on with
    | zero => simp
    | neg _ e => simp only [map_neg,e]
    | add _ _ e h => simp only [map_add,e,h]
    | of l =>
      change reindex _ (liftEmpty _ _ (word l)) = liftEmpty _ _ (reindex _ (word l))
      cases l <;> simp
  | succ n ih =>
    induction z using FreeAbelianGroup.induction_on with
    | zero => simp
    | neg _ e => simp only [map_neg,e]
    | add _ _ e h => simp only [map_add,e,h]
    | of l =>
      change reindex _ (sectionRaw _ _ (word l)) = sectionRaw _ _ (reindex _ (word l))
      cases l with
      | nil => rw [section_nil,reindex_word,List.map_nil,section_nil]
      | cons x xs => rw [section_cons,reindex_prepend,ih,reindex_faces,reindex_word,
          List.map_cons,section_cons]

lemma section_empty_boundary (z : Raw X) : boundary _ (sectionRaw X 0 z) = 0 := by
  induction z using FreeAbelianGroup.induction_on with
  | zero => simp
  | neg _ e => simp only [map_neg,e,neg_zero]
  | add _ _ e h => simp only [map_add,e,h,add_zero]
  | of l =>
    change boundary _ (liftEmpty _ _ (word l)) = 0
    cases l <;> simp

lemma section_boundary (n : ℕ) (z : Raw X) :
    boundary _ (sectionRaw X (n+1) z) = sectionRaw X n (boundary _ z) := by
  induction n generalizing z with
  | zero =>
    induction z using FreeAbelianGroup.induction_on with
    | zero => simp
    | neg _ e => simp only [map_neg,e]
    | add _ _ e h => simp only [map_add,e,h]
    | of l =>
      change boundary _ (sectionRaw _ _ (word l)) = sectionRaw _ _ (boundary _ (word l))
      cases l with
      | nil => simp [section_nil]
      | cons x xs => rw [section_cons,boundary_prepend,section_empty_boundary,map_zero,
          sub_zero,boundary_word]
  | succ n ih =>
    induction z using FreeAbelianGroup.induction_on with
    | zero => simp
    | neg _ e => simp only [map_neg,e]
    | add _ _ e h => simp only [map_add,e,h]
    | of l =>
      change boundary _ (sectionRaw _ _ (word l)) = sectionRaw _ _ (boundary _ (word l))
      cases l with
      | nil => simp [section_nil]
      | cons x xs => rw [section_cons,boundary_prepend,ih,boundary_faces,map_zero,map_zero,
          sub_zero,boundary_word]

lemma section_degenerate (n : ℕ) {z : Raw X} (h : z ∈ degenerateChains X) :
    sectionRaw X n z = 0 := by
  induction n generalizing z with
  | zero =>
    apply AddMonoidHom.mem_ker.mp
    apply (AddSubgroup.closure_le _).mpr _ h
    rintro _ ⟨l,hl,rfl⟩
    cases hl <;> exact AddMonoidHom.mem_ker.mpr (liftEmpty_cons _ _)
  | succ n ih =>
    apply AddMonoidHom.mem_ker.mp
    apply (AddSubgroup.closure_le _).mpr _ h
    rintro _ ⟨l,hl,rfl⟩
    apply AddMonoidHom.mem_ker.mpr
    cases l with
    | nil => cases hl
    | cons x xs => rw [section_cons,ih (faces_degenerate hl),map_zero]

lemma section_difference (n : ℕ) (l : List X) (hl : l.length ≤ n) :
    sectionRaw X n (word l) - word l ∈ degenerateChains X := by
  induction n generalizing l with
  | zero =>
    have e : l = [] := by simpa using hl
    rw [e,section_nil,sub_self]
    exact AddSubgroup.zero_mem _
  | succ n ih =>
    cases l with
    | nil => rw [section_nil,sub_self]; exact AddSubgroup.zero_mem _
    | cons x xs =>
      have h : sectionRaw X n (faces (x::xs)) - faces (x::xs) ∈ degenerateChains X := by
        refine map_words (T:=degenerateChains X) (f:=sectionRaw X n - AddMonoidHom.id (Raw X)) ?_ (faces_words (x::xs))
        intro v hv
        exact ih v (by have := hv.length; omega)
      have a := prepend_degenerate x h
      rw [map_sub,faces_cons x xs,map_sub (prepend x),prepend_word] at a
      rw [section_cons,faces_cons]
      have d := (degenerateChains X).sub_mem a (prepend_twice x (faces xs))
      rw [sub_sub_eq_add_sub,sub_right_comm,add_sub_cancel_right] at d
      exact d

end HaefligerThurston.AffinePlot.Stairs
