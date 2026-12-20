import FiniteDirect.RefinementPaths

/-!
# The integral ordered staircase before killing degenerate tuples

At each common splitting vertex shuffle the front and back faces.
The formula includes the exceptional empty tuple, so it commutes
with the augmented boundary on all words.
-/
noncomputable section
namespace FiniteOrderTools.AffinePlot.Stairs
open Refinement Refinement.Tuples

variable {X Y : Type}

def appendOne (x : X) : Raw X →+ Raw X :=
  FreeAbelianGroup.lift (fun l => word (l ++ [x]))

@[simp] lemma appendOne_word (x : X) (u : List X) :
    appendOne x (word u) = word (u ++ [x]) := FreeAbelianGroup.lift_apply_of _ _

lemma appendOne_prepend (x y : X) (z : Raw X) :
    appendOne x (prepend y z) = prepend y (appendOne x z) := by
  induction z using FreeAbelianGroup.induction_on with
  | zero => simp
  | of l => change appendOne x (prepend y (word l)) = _; rw [prepend_word,appendOne_word]; simp [word]
  | neg _ ih => simp only [map_neg,ih]
  | add _ _ ih ik => simp only [map_add,ih,ik]

lemma faces_appendOne (u : List X) (x : X) :
    faces (u ++ [x]) = appendOne x (faces u) + sign _ u.length (word u) := by
  induction u with
  | nil => simp [faces_cons]
  | cons y u ih =>
    rw [List.cons_append,faces_cons,ih,faces_cons,map_sub,appendOne_word,appendOne_prepend,
      List.length_cons,sign_succ,map_add,sign_natural,prepend_word]
    abel

def cuts (u : List X) : List X → Raw (X × X)
  | [] => 0
  | x::xs => shuffle (u ++ [x]) (x::xs) + cuts (u ++ [x]) xs

def front (l : List X) : Raw X →+ Raw (X × X) := FreeAbelianGroup.lift (fun u => cuts u l)
def back (u : List X) : Raw X →+ Raw (X × X) := FreeAbelianGroup.lift (cuts u)

@[simp] lemma front_word (u l : List X) : front l (word u) = cuts u l :=
  FreeAbelianGroup.lift_apply_of _ _
@[simp] lemma back_word (u l : List X) : back u (word l) = cuts u l :=
  FreeAbelianGroup.lift_apply_of _ _

@[simp] lemma front_nil (z : Raw X) : front [] z = 0 := by
  induction z using FreeAbelianGroup.induction_on with
  | zero => simp
  | of l => exact (front_word l []).trans rfl
  | neg _ ih => simp only [map_neg,ih,neg_zero]
  | add _ _ ih ik => simp only [map_add,ih,ik,add_zero]

lemma front_cons (x : X) (xs : List X) (z : Raw X) :
    front (x::xs) z = left (x::xs) (appendOne x z) + front xs (appendOne x z) := by
  induction z using FreeAbelianGroup.induction_on with
  | zero => simp
  | of u =>
    change front _ (word u) = left _ (appendOne x (word u)) + front _ (appendOne x (word u))
    rw [front_word,appendOne_word,front_word,left_word,cuts]
  | neg _ ih => simp only [map_neg,ih]; abel
  | add _ _ ih ik => simp only [map_add,ih,ik]; abel

lemma back_prepend (u : List X) (x : X) (z : Raw X) :
    back u (prepend x z) =
      rightFactor (u ++ [x]) (prepend x z) + back (u ++ [x]) z := by
  induction z using FreeAbelianGroup.induction_on with
  | zero => simp
  | of l =>
    change back _ (prepend x (word l)) = rightFactor _ (prepend x (word l)) + back _ (word l)
    rw [prepend_word,back_word,back_word,rightFactor_word,cuts]
  | neg _ ih => simp only [map_neg,ih]; abel
  | add _ _ ih ik => simp only [map_add,ih,ik]; abel

def tip (u : List X) : List X → Raw (X × X)
  | [] => 0
  | x::xs => exceptional (u ++ [x]) (x::xs)

lemma tip_append (u : List X) (x : X) (l : List X) : tip (u ++ [x]) l = 0 := by
  cases l with
  | nil => rfl
  | cons y ys =>
    cases u with
    | nil => rfl
    | cons z u =>
      rw [tip,List.cons_append,List.cons_append,exceptional]
      exact terminal_zero_left (by simp) _

theorem cuts_boundary (u l : List X) :
    boundary _ (cuts u l) =
      front l (faces u) + sign _ u.length (back u (faces l)) +
      sign _ u.length (shuffle u l) + tip u l := by
  induction l generalizing u with
  | nil => simp [cuts,tip]
  | cons x xs ih =>
    rw [cuts,map_add,shuffle_boundary,ih,tip_append,front_cons,tip]
    simp only [faces_appendOne,faces_cons,map_add,map_sub,sign_natural,left_word,back_word,
      front_word,rightFactor_word,back_prepend,List.length_append,List.length_singleton,
      Nat.add_sub_cancel,sign_succ]
    abel

end FiniteOrderTools.AffinePlot.Stairs
