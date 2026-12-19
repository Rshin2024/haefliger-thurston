import VerticalRaw

/-! Natural homotopy to the projection, formed by coning the residual
at the first vertex in order of increasing arity. -/
noncomputable section
namespace HaefligerThurston.Vertical
open Refinement Refinement.Tuples
open Placement.Linear
open scoped Classical
variable {X Y V : Type} {n m k : ℕ}

def extend (H : Raw X →+ Raw X) :
    List X → Raw X
  | [] => 0
  | x::xs => prepend x (difference X (word (x::xs)) - H (faces (x::xs)))

def stage (X : Type) : ℕ → Raw X →+ Raw X
  | 0 => 0
  | n+1 => FreeAbelianGroup.lift (extend (stage X n))

lemma stage_empty (n : ℕ) : stage X n (word []) = 0 := by
  cases n with
  | zero => rfl
  | succ => exact (FreeAbelianGroup.lift_apply_of _ _).trans rfl

lemma stage_step (n : ℕ) (x : X) (l : List X) :
    stage X (n+1) (word (x::l)) = prepend x
      (difference X (word (x::l)) - stage X n (faces (x::l))) :=
  FreeAbelianGroup.lift_apply_of (extend (stage X n)) _

lemma stage_maps (n : ℕ) (f : X → Y) (z : Raw X) :
    reindex f (stage X n z) = stage Y n (reindex f z) := by
  induction n generalizing z with
  | zero => simp [stage]
  | succ n ih =>
    induction z using FreeAbelianGroup.induction_on with
    | zero => simp
    | neg _ u => simp only [map_neg,u]
    | add _ _ u v => simp only [map_add,u,v]
    | of l =>
      change reindex _ (stage _ _ (word l)) = stage _ _ (reindex _ (word l))
      cases l with
      | nil => rw [stage_empty,map_zero,reindex_word,List.map_nil,stage_empty]
      | cons x l =>
        rw [stage_step,reindex_prepend,map_sub,difference_maps,ih,reindex_faces,
          reindex_word,List.map_cons,stage_step]

lemma on_faces {g k : Raw X →+ Raw Y} (l : List X)
    (e : ∀ v : List X, v.length + 1 = l.length → g (word v) = k (word v)) :
    g (faces l) = k (faces l) := by
  apply eq_of_span _ (faces_words l)
  rintro _ ⟨v,h,rfl⟩
  exact e _ h.length

lemma stable (n m : ℕ) (l : List X)
    (u : l.length ≤ n) (v : l.length ≤ m) :
    stage X n (word l) = stage X m (word l) := by
  induction n generalizing m l with
  | zero =>
    have e : l = [] := by simpa using u
    subst l;rw [stage_empty,stage_empty]
  | succ n ih =>
    cases l with
    | nil => rw [stage_empty,stage_empty]
    | cons x l =>
      cases m with
      | zero => simp at v
      | succ m =>
        rw [stage_step,stage_step,on_faces (g:=stage X n) (k:=stage X m)
          (x::l) (fun z hz => ih m z (by omega) (by omega))]


def prism (X : Type) : Raw X →+ Raw X :=
  FreeAbelianGroup.lift fun l => stage X l.length (word l)

lemma prism_word (l : List X) :
    prism X (word l) = stage X l.length (word l) := FreeAbelianGroup.lift_apply_of _ _

lemma prism_empty : prism X (word []) = 0 := by
  rw [prism_word,stage_empty]

lemma prism_cons (x : X) (l : List X) :
    prism X (word (x::l)) = prepend x
      (difference X (word (x::l)) - prism X (faces (x::l))) := by
  rw [prism_word,List.length_cons,stage_step]
  have h : stage X l.length (faces (x::l)) = prism X (faces (x::l)) := by
    apply on_faces
    intro v e
    rw [prism_word,show v.length = l.length by simp at e;exact e]
  rw [h]

lemma prism_maps (f : X → Y) (z : Raw X) :
    reindex f (prism X z) = prism Y (reindex f z) := by
  induction z using FreeAbelianGroup.induction_on with
  | zero => simp
  | neg _ u => simp only [map_neg,u]
  | add _ _ u v => simp only [map_add,u,v]
  | of l =>
    change reindex _ (prism X (word l)) = prism Y (reindex _ (word l))
    rw [prism_word,stage_maps,reindex_word,prism_word,List.length_map]

lemma prism_formula (l : List X) :
    boundary _ (prism X (word l)) + prism X (boundary X (word l)) =
      difference X (word l) := by
  have aux (n : ℕ) (v : List X) (u : v.length ≤ n) :
      boundary _ (prism X (word v)) + prism X (boundary X (word v)) =
        difference X (word v) := by
    induction n generalizing v with
    | zero =>
      have e : v = [] := by simpa using u
      subst v;simp [prism_empty,difference_nil]
    | succ n ih =>
      cases v with
      | nil => simp [prism_empty,difference_nil]
      | cons x l =>
        have t := on_faces (g:= (boundary _).comp (prism X) + (prism X).comp (boundary X))
          (k:=difference X) (x::l) (fun z h => ih z (by omega))
        rw [AddMonoidHom.add_apply,AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,
          boundary_faces,map_zero,add_zero] at t
        rw [prism_cons,boundary_prepend,map_sub,difference_comm,boundary_word,t,
          sub_self,map_zero,sub_zero,sub_add_cancel]
  exact aux _ l le_rfl

theorem homotopy (z : Raw X) :
    boundary _ (prism X z) + prism X (boundary _ z) =
      z - projection X z := by
  induction z using FreeAbelianGroup.induction_on with
  | zero => simp
  | neg _ ih => simp only [map_neg,←neg_add,ih,neg_sub,neg_sub_neg]
  | add _ _ ih ik =>
    simp only [map_add]
    rw [add_add_add_comm,ih,ik,sub_add_sub_comm]
  | of l => exact prism_formula l

end HaefligerThurston.Vertical
