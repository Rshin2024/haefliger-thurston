import GridMesh

/-! A cone on the first constant graph. -/
noncomputable section
namespace HaefligerThurston.Diagram.Grid
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open HaefligerThurston.AffinePlot.Stairs
variable {X Y V Ω : Type} {n m k : ℕ}

def difference (a : List (Weight Ω)) (X : Type) :=
  reindex (constant Ω) - mesh Ω X a

lemma difference_nil (a : List (Weight Ω)) : difference a X (word []) = 0 := by
  rw [difference,AddMonoidHom.sub_apply,reindex_word,List.map_nil,mesh_empty,sub_self]

lemma difference_comm (a : List (Weight Ω)) (z : Raw X) :
    boundary _ (difference a X z) = difference a X (boundary _ z) := by
  rw [difference,AddMonoidHom.sub_apply,AddMonoidHom.sub_apply,map_sub,mesh_comm,reindex_boundary]

lemma difference_maps (a : List (Weight Ω)) (f : X → Y) (z : Raw X) :
    reindex (change Ω f) (difference a X z) = difference a Y (reindex f z) := by
  rw [difference,difference,AddMonoidHom.sub_apply,AddMonoidHom.sub_apply,map_sub,mesh_natural,
    reindex_comp,reindex_comp]
  rfl

def extend (a : List (Weight Ω)) (H : Raw X →+ Raw (Parameter Ω X)) :
    List X → Raw (Parameter Ω X)
  | [] => 0
  | x::xs => prepend (constant Ω x) (difference a X (word (x::xs)) - H (faces (x::xs)))

def stage (a : List (Weight Ω)) (X : Type) : ℕ → Raw X →+ Raw (Parameter Ω X)
  | 0 => 0
  | n+1 => FreeAbelianGroup.lift (extend a (stage a X n))

lemma stage_empty (a : List (Weight Ω)) (n : ℕ) : stage a X n (word []) = 0 := by
  cases n with
  | zero => rfl
  | succ => exact (FreeAbelianGroup.lift_apply_of _ _).trans rfl

lemma stage_step (a : List (Weight Ω)) (n : ℕ) (x : X) (l : List X) :
    stage a X (n+1) (word (x::l)) = prepend (constant Ω x)
      (difference a X (word (x::l)) - stage a X n (faces (x::l))) :=
  FreeAbelianGroup.lift_apply_of (extend a (stage a X n)) _

lemma stage_maps (a : List (Weight Ω)) (n : ℕ) (f : X → Y) (z : Raw X) :
    reindex (change Ω f) (stage a X n z) = stage a Y n (reindex f z) := by
  induction n generalizing z with
  | zero => simp [stage]
  | succ n ih =>
    induction z using FreeAbelianGroup.induction_on with
    | zero => simp
    | neg _ u => simp only [map_neg,u]
    | add _ _ u v => simp only [map_add,u,v]
    | of l =>
      change reindex _ (stage _ _ _ (word l)) = stage _ _ _ (reindex _ (word l))
      cases l with
      | nil => rw [stage_empty,map_zero,reindex_word,List.map_nil,stage_empty]
      | cons x l =>
        rw [stage_step,reindex_prepend,map_sub,difference_maps,ih,reindex_faces,
          reindex_word,List.map_cons,stage_step]
        rfl

lemma on_faces {g k : Raw X →+ Raw Y} (l : List X)
    (e : ∀ v : List X, v.length + 1 = l.length → g (word v) = k (word v)) :
    g (faces l) = k (faces l) := by
  apply eq_of_span _ (faces_words l)
  rintro _ ⟨v,h,rfl⟩
  exact e _ h.length

lemma stable (a : List (Weight Ω)) (n m : ℕ) (l : List X)
    (u : l.length ≤ n) (v : l.length ≤ m) :
    stage a X n (word l) = stage a X m (word l) := by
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
        rw [stage_step,stage_step,on_faces (g:=stage a X n) (k:=stage a X m)
          (x::l) (fun z hz => ih m z (by omega) (by omega))]

end HaefligerThurston.Diagram.Grid
