import GridPrism

/-! Exact homotopy for arbitrary spatial selectors. -/
noncomputable section
namespace HaefligerThurston.Diagram.Grid
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open HaefligerThurston.AffinePlot.Stairs
variable {X Y V Ω : Type} {n m k : ℕ}

def prism (a : List (Weight Ω)) (X : Type) : Raw X →+ Raw (Parameter Ω X) :=
  FreeAbelianGroup.lift fun l => stage a X l.length (word l)

lemma prism_word (a : List (Weight Ω)) (l : List X) :
    prism a X (word l) = stage a X l.length (word l) := FreeAbelianGroup.lift_apply_of _ _

lemma prism_empty (a : List (Weight Ω)) : prism a X (word []) = 0 := by
  rw [prism_word,stage_empty]

lemma prism_cons (a : List (Weight Ω)) (x : X) (l : List X) :
    prism a X (word (x::l)) = prepend (constant Ω x)
      (difference a X (word (x::l)) - prism a X (faces (x::l))) := by
  rw [prism_word,List.length_cons,stage_step]
  have h : stage a X l.length (faces (x::l)) = prism a X (faces (x::l)) := by
    apply on_faces
    intro v e
    rw [prism_word,show v.length = l.length by simp at e;exact e]
  rw [h]

lemma prism_maps (a : List (Weight Ω)) (f : X → Y) (z : Raw X) :
    reindex (change Ω f) (prism a X z) = prism a Y (reindex f z) := by
  induction z using FreeAbelianGroup.induction_on with
  | zero => simp
  | neg _ u => simp only [map_neg,u]
  | add _ _ u v => simp only [map_add,u,v]
  | of l =>
    change reindex _ (prism a X (word l)) = prism a Y (reindex _ (word l))
    rw [prism_word,stage_maps,reindex_word,prism_word,List.length_map]

lemma prism_formula (a : List (Weight Ω)) (l : List X) :
    boundary _ (prism a X (word l)) + prism a X (boundary X (word l)) =
      difference a X (word l) := by
  have aux (n : ℕ) (v : List X) (u : v.length ≤ n) :
      boundary _ (prism a X (word v)) + prism a X (boundary X (word v)) =
        difference a X (word v) := by
    induction n generalizing v with
    | zero =>
      have e : v = [] := by simpa using u
      subst v;simp [prism_empty,difference_nil]
    | succ n ih =>
      cases v with
      | nil => simp [prism_empty,difference_nil]
      | cons x l =>
        have t := on_faces (g:= (boundary _).comp (prism a X) + (prism a X).comp (boundary X))
          (k:=difference a X) (x::l) (fun z h => ih z (by omega))
        rw [AddMonoidHom.add_apply,AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,
          boundary_faces,map_zero,add_zero] at t
        rw [prism_cons,boundary_prepend,map_sub,difference_comm,boundary_word,t,
          sub_self,map_zero,sub_zero,sub_add_cancel]
  exact aux _ l le_rfl

theorem homotopy (a : List (Weight Ω)) (z : Raw X) :
    boundary _ (prism a X z) + prism a X (boundary _ z) =
      reindex (constant Ω) z - mesh Ω X a z := by
  induction z using FreeAbelianGroup.induction_on with
  | zero => simp
  | neg _ ih => simp only [map_neg,←neg_add,ih,neg_sub,neg_sub_neg]
  | add _ _ ih ik =>
    simp only [map_add]
    rw [add_add_add_comm,ih,ik,sub_add_sub_comm]
  | of l => exact prism_formula a l

end HaefligerThurston.Diagram.Grid
