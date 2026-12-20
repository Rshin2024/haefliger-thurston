import TransportCore.AssemblyPrisms

/-!
# Coherent subdivision before application of the internal chain maps

The lift of a tuple is computed recursively from the lifts of its faces.
A separate finite plan may be used on every tuple. Indices may be
retained as tags on the input vertices. Compatibility with relabeling
then ensures that a face can be computed in its own list of indices.
-/

namespace FiniteOrderTools.Assembly.Prism
noncomputable section
open Refinement Refinement.Tuples

variable {X Y U V : Type}

structure Plan (X Y : Type) where
  center : X → List X → Y
  steps : X → List X → List (Y → Y)

namespace Plan

variable (D : Plan X Y)

def stage : ℕ → Raw X →+ Raw Y
  | 0 => FreeAbelianGroup.lift (fun xs => match xs with
      | [] => word []
      | _::_ => 0)
  | n+1 => FreeAbelianGroup.lift (fun xs => match xs with
      | [] => word []
      | x::ts => cone (D.center x ts) id (D.steps x ts) (stage n (faces (x::ts))))

lemma stage_empty (n : ℕ) : D.stage n (word []) = word [] := by
  cases n <;> rw [stage] <;> exact FreeAbelianGroup.lift_apply_of _ _

lemma stage_zero (x : X) (ts : List X) : D.stage 0 (word (x::ts)) = 0 := by
  rw [stage]
  exact FreeAbelianGroup.lift_apply_of _ _

lemma stage_next (n : ℕ) (x : X) (ts : List X) :
    D.stage (n+1) (word (x::ts)) =
      cone (D.center x ts) id (D.steps x ts) (D.stage n (faces (x::ts))) := by
  rw [stage]
  exact FreeAbelianGroup.lift_apply_of _ _

lemma consistent {n : ℕ} {ts : List X} (h : ts.length ≤ n) :
    D.stage (n+1) (word ts) = D.stage n (word ts) := by
  induction n generalizing ts with
  | zero =>
    have t : ts = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [t,stage_empty,stage_empty]
  | succ n ih =>
    cases ts with
    | nil => rw [stage_empty,stage_empty]
    | cons x ts =>
      rw [stage_next,stage_next]
      congr 1
      apply eq_of_span _ (faces_words _)
      rintro w ⟨u,e,rfl⟩
      exact ih (by have a := e.length; omega)

theorem stage_boundary {n : ℕ} {ts : List X} (h : ts.length ≤ n) :
    boundary _ (D.stage n (word ts)) = D.stage n (faces ts) := by
  induction n generalizing ts with
  | zero =>
    have t : ts = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [t,stage_empty,boundary_word,faces_nil,faces_nil,map_zero]
  | succ n ih =>
    cases ts with
    | nil => rw [stage_empty,boundary_word,faces_nil,faces_nil,map_zero]
    | cons x ts =>
      have stable : D.stage (n+1) (faces (x::ts)) = D.stage n (faces (x::ts)) := by
        apply eq_of_span _ (faces_words _)
        rintro w ⟨u,e,rfl⟩
        exact D.consistent (by have a := e.length; omega)
      have a : ((boundary Y).comp (D.stage n)) (faces (x::ts)) =
          ((D.stage n).comp (boundary X)) (faces (x::ts)) := by
        apply eq_of_span _ (faces_words _)
        rintro w ⟨u,e,rfl⟩
        rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,boundary_word]
        exact ih (by have a := e.length; omega)
      rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,boundary_faces,map_zero] at a
      rw [stable,stage_next,cone_cycle _ _ _ a,reindex_id]

def lift : Raw X →+ Raw Y :=
  FreeAbelianGroup.lift fun xs => D.stage xs.length (word xs)

lemma lift_word (xs : List X) : D.lift (word xs) = D.stage xs.length (word xs) :=
  FreeAbelianGroup.lift_apply_of _ _

lemma lift_nil : D.lift (word []) = word [] := by rw [lift_word,stage_empty]

lemma lift_faces (x : X) (ts : List X) : D.lift (faces (x::ts)) =
    D.stage ts.length (faces (x::ts)) := by
  apply eq_of_span _ (faces_words _)
  rintro w ⟨u,e,rfl⟩
  rw [lift_word,show u.length = ts.length by have a := e.length; simp only [List.length_cons] at a; omega]

lemma lift_next (x : X) (ts : List X) :
    D.lift (word (x::ts)) =
      cone (D.center x ts) id (D.steps x ts) (D.lift (faces (x::ts))) := by
  rw [lift_word,List.length_cons,stage_next,lift_faces]

@[simp] lemma vertex (x : X) : D.lift (word [x]) = word [D.center x []] := by
  rw [lift_next,faces_cons,faces_nil,map_zero,sub_zero,lift_nil,cone_nil]

theorem chain (z : Raw X) : boundary Y (D.lift z) = D.lift (boundary X z) := by
  induction z using FreeAbelianGroup.induction_on with
  | zero => simp
  | of xs =>
    change boundary Y (D.lift (word xs)) = D.lift (boundary X (word xs))
    rw [boundary_word,lift_word,D.stage_boundary (le_refl xs.length)]
    apply eq_of_span _ (faces_words _)
    rintro w ⟨u,e,rfl⟩
    rw [lift_word,← e.length,D.consistent (le_refl _)]
  | neg _ ih => rw [map_neg,map_neg,map_neg,map_neg,ih]
  | add _ _ ix iy => rw [map_add,map_add,map_add,map_add,ix,iy]

/-- The support test does not cancel coincident terms prematurely. -/
inductive Occurs : List X → List Y → Prop
  | nil : Occurs [] []
  | via {x : X} {xs us : List X} {ys zs : List Y} (e : Face (x::xs) us)
      (h : Occurs us ys) (p : Trail id (D.steps x xs) (D.center x xs) ys zs) : Occurs (x::xs) zs

variable {D : Plan X Y}

lemma Occurs.length {xs ys} (h : D.Occurs xs ys) : ys.length = xs.length := by
  induction h with
  | nil => rfl
  | via e _ p ih => rw [p.length,ih,e.length]

variable (D : Plan X Y)

theorem support (xs : List X) : D.lift (word xs) ∈ words (D.Occurs xs) := by
  generalize hn : xs.length = n
  induction n using Nat.strong_induction_on generalizing xs with
  | h n ih =>
    cases xs with
    | nil => rw [lift_nil]; exact word_mem .nil
    | cons x ts =>
      rw [lift_next]
      change ((cone (D.center x ts) id (D.steps x ts)).comp D.lift) (faces (x::ts)) ∈ _
      apply map_words _ (faces_words _)
      intro us e
      rw [AddMonoidHom.comp_apply]
      apply map_words _ (ih us.length (by have a := e.length; omega) us rfl)
      intro ys h
      exact included (fun _ p => Occurs.via e h p) (cone_word _ _ _ _)

structure Along (E : Plan U V) (f : X → U) (g : Y → V) : Prop where
  center : ∀ x xs, g (D.center x xs) = E.center (f x) (xs.map f)
  steps : ∀ x xs, List.Forall₂ (Respects g) (D.steps x xs) (E.steps (f x) (xs.map f))

variable {D : Plan X Y} {E : Plan U V} {f : X → U} {g : Y → V}

lemma Along.stage_commute (h : D.Along E f g) (n : ℕ) (z : Raw X) :
    reindex g (D.stage n z) = E.stage n (reindex f z) := by
  induction n generalizing z with
  | zero =>
    induction z using FreeAbelianGroup.induction_on with
    | zero => simp
    | neg _ e => simp only [map_neg,e]
    | add _ _ ex ey => simp only [map_add,ex,ey]
    | of xs =>
      change reindex g (D.stage 0 (word xs)) = E.stage 0 (reindex f (word xs))
      cases xs with
      | nil => simp [stage_empty]
      | cons => simp [stage_zero]
  | succ n ih =>
    induction z using FreeAbelianGroup.induction_on with
    | zero => simp
    | neg _ e => simp only [map_neg,e]
    | add _ _ ex ey => simp only [map_add,ex,ey]
    | of xs =>
      change reindex g (D.stage (n+1) (word xs)) = E.stage (n+1) (reindex f (word xs))
      cases xs with
      | nil => simp [stage_empty]
      | cons x xs =>
        rw [reindex_word,List.map_cons,stage_next,stage_next,
          cone_compatible g (f := id) (F := id) (fun _ => rfl) (h.steps x xs),h.center,
          ih,reindex_faces,List.map_cons]

theorem Along.natural (h : D.Along E f g) (z : Raw X) :
    reindex g (D.lift z) = E.lift (reindex f z) := by
  induction z using FreeAbelianGroup.induction_on with
  | zero => simp
  | neg _ e => simp only [map_neg,e]
  | add _ _ ex ey => simp only [map_add,ex,ey]
  | of xs =>
    change reindex g (D.lift (word xs)) = E.lift (reindex f (word xs))
    rw [lift_word,h.stage_commute,reindex_word,lift_word,List.length_map]

end Plan

end
end FiniteOrderTools.Assembly.Prism
