import GridHom
import PlaceComplexMap

/-! Projection to signed representatives before simplicial normalization. -/
noncomputable section
namespace HaefligerThurston.Vertical
open Refinement Refinement.Tuples
open Placement.Linear
open scoped Classical
variable {X Y V : Type} {n m k : ℕ}

def projection (X : Type) := Diagram.Grid.normalize X

lemma projection_nil : projection X (word []) = word [] := by
  rw [projection,Diagram.Grid.on_word,Diagram.Grid.differences]

lemma projection_boundary (x : Raw X) :
    boundary X (projection X x) = projection X (boundary X x) := by
  induction x using FreeAbelianGroup.induction_on with
  | zero => simp
  | neg _ ih => simp only [map_neg,ih]
  | add _ _ ih ik => simp only [map_add,ih,ik]
  | of l =>
    change boundary X (projection X (word l)) = projection X (boundary X (word l))
    rw [boundary_word];exact Diagram.Grid.boundary_word_map _

lemma projection_map (f : X→Y) (z : Raw X) :
    reindex f (projection X z) = projection Y (reindex f z) := by
  induction z using FreeAbelianGroup.induction_on with
  | zero => simp
  | neg _ ih => simp only [map_neg,ih]
  | add _ _ ih ik => simp only [map_add,ih,ik]
  | of l =>
    change reindex f (projection X (word l)) = projection Y (reindex f (word l))
    rw [reindex_word];exact Diagram.Grid.maps _ _

lemma projection_idem (z : Raw X) : projection X (projection X z) = projection X z := by
  induction z using FreeAbelianGroup.induction_on with
  | zero => simp
  | neg _ ih => simp only [map_neg,ih]
  | add _ _ ih ik => simp only [map_add,ih,ik]
  | of l =>
    exact sub_eq_zero.mp ((map_sub (projection X) _ _).symm.trans
      (Diagram.Grid.zero_group (Diagram.Grid.defect l)))

def difference (X : Type) := AddMonoidHom.id (Raw X) - projection X
lemma difference_nil : difference X (word []) = 0 := by
  rw [difference,AddMonoidHom.sub_apply,AddMonoidHom.id_apply,projection_nil,sub_self]

lemma difference_comm (z : Raw X) : boundary X (difference X z) = difference X (boundary X z) := by
  simp only [difference,AddMonoidHom.sub_apply,AddMonoidHom.id_apply,map_sub,projection_boundary]

lemma difference_maps (f : X → Y) (z : Raw X) :
    reindex f (difference X z) = difference Y (reindex f z) := by
  simp only [difference,AddMonoidHom.sub_apply,AddMonoidHom.id_apply,map_sub,projection_map]

end HaefligerThurston.Vertical
