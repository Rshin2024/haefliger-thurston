import AffinePlotDyadic
import AffinePlotCount

/-! Natural subtraction of adjacent differences on the augmented raw complex. -/
noncomputable section
namespace HaefligerThurston.Diagram.Grid
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open HaefligerThurston.AffinePlot.Stairs
variable {X Y V Ω : Type} {n m k : ℕ}

def differences : List X → Raw X
  | [] => word []
  | [x] => word [x]
  | x :: y :: l =>
    (prepend x - prepend y) (differences (y :: l))

def normalize (X : Type) : Raw X →+ Raw X := FreeAbelianGroup.lift differences

lemma on_word (l : List X) : normalize X (word l) = differences l :=
  FreeAbelianGroup.lift_apply_of _ _

lemma on_pair (x y : X) (l : List X) :
    normalize X (word (x::y::l)) =
      prepend x (normalize X (word (y::l))) - prepend y (normalize X (word (y::l))) := by
  rw [on_word,on_word,differences,AddMonoidHom.sub_apply]

lemma against (x y : X) (z : Raw X) :
    normalize X (prepend x z) - normalize X (prepend y z) =
      prepend x (normalize X z) - prepend y (normalize X z) := by
  induction z using FreeAbelianGroup.induction_on with
  | zero => simp
  | neg _ ih => simp only [map_neg,neg_sub_neg]; simpa only [neg_sub] using congrArg Neg.neg ih
  | add _ _ u v =>
    simp only [map_add]
    rw [add_sub_add_comm,u,v,add_sub_add_comm]
  | of l =>
    change normalize X (prepend x (word l)) - normalize X (prepend y (word l)) = _
    rw [prepend_word,prepend_word]
    cases l with
    | nil => rw [on_word,on_word,on_word,differences,differences,differences,prepend_word,prepend_word]
    | cons a s => rw [on_pair,on_pair];abel

lemma zero_degenerate {l : List X} (e : Degenerate l) : normalize X (word l) = 0 := by
  induction e with
  | repeated => rw [on_pair,sub_self]
  | @extend x t h ih =>
    cases t with
    | nil => cases h
    | cons y s => rw [on_pair,ih,map_zero,map_zero,sub_zero]

lemma zero_group {z : Raw X} (e : z ∈ degenerateChains X) : normalize X z = 0 := by
  apply AddMonoidHom.mem_ker.mp
  apply map_of_span (f:=AddMonoidHom.id _) _ e
  rintro _ ⟨l,h,rfl⟩
  exact AddMonoidHom.mem_ker.mpr (zero_degenerate h)

lemma maps (f : X → Y) (l : List X) :
    reindex f (normalize X (word l)) = normalize Y (word (l.map f)) := by
  induction l with
  | nil => simp [on_word,differences]
  | cons x l ih =>
    cases l with
    | nil => simp [on_word,differences]
    | cons y l =>
      rw [on_pair,map_sub,reindex_prepend,reindex_prepend,ih];simp only [List.map_cons,on_pair]

lemma boundary_word_map (l : List X) :
    boundary X (normalize X (word l)) = normalize X (faces l) := by
  induction l with
  | nil => simp [on_word,differences]
  | cons x l ih =>
    cases l with
    | nil => simp [on_word,differences,faces_cons]
    | cons y l =>
      have u := zero_group (faces_degenerate (.repeated y l))
      rw [faces_cons,map_sub,sub_eq_zero] at u
      rw [on_pair,map_sub,boundary_prepend,boundary_prepend,ih,faces_cons x,map_sub]
      have v := against x y (faces (y::l))
      rw [←u] at v
      rw [sub_sub_sub_cancel_left]
      simpa only [neg_sub] using congrArg Neg.neg v.symm

end HaefligerThurston.Diagram.Grid
