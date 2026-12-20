import FiniteDirect.RefinementPrism

/-!
# The signed shuffle on tuple chains

The two possible first steps give a recursion on the sum of lengths.
A first step in the second factor introduces one inversion per remaining
step in the first factor. This file computes the differential, including
the extra empty tuple in the auxiliary augmented complex.
-/

namespace FiniteOrderTools.Refinement.Tuples

variable {X Y Z : Type}

/-- The only terminal contribution to the shuffle, before prepending
the initial vertex. -/
def terminal (xs : List X) (ys : List Y) : Raw Z :=
  match xs,ys with
  | [],[] => word []
  | _,_ => 0

lemma terminal_swap (xs : List X) (ys : List Y) :
    (terminal xs ys : Raw Z) = terminal ys xs := by
  cases xs <;> cases ys <;> rfl

@[simp] lemma boundary_terminal (xs : List X) (ys : List Y) :
    boundary Z (terminal xs ys) = 0 := by
  cases xs <;> cases ys <;> simp [terminal]

def exceptional (xs : List X) (ys : List Y) : Raw Z :=
  match xs,ys with
  | _::xs,_::ys => terminal xs ys
  | _,_ => 0

def atEmpty (ys : List Y) : Raw X →+ Raw Z :=
  FreeAbelianGroup.lift (fun xs => terminal xs ys)

@[simp] lemma atEmpty_word (xs : List X) (ys : List Y) :
    (atEmpty ys (word xs) : Raw Z) = terminal xs ys := FreeAbelianGroup.lift_apply_of _ _

@[simp] lemma atEmpty_prepend (x : X) (z : Raw X) (ys : List Y) :
    (atEmpty ys (prepend x z) : Raw Z) = 0 := by
  induction z using FreeAbelianGroup.induction_on with
  | zero => simp
  | of xs =>
    change (atEmpty ys (prepend x (word xs)) : Raw Z) = 0
    rw [prepend_word,atEmpty_word]; cases ys <;> rfl
  | neg _ ih => rw [map_neg,map_neg,ih,neg_zero]
  | add _ _ ih ik => rw [map_add,map_add,ih,ik,add_zero]

lemma atEmpty_faces (xs : List X) (y : Y) (ys : List Y) :
    (atEmpty ys (faces xs) : Raw Z) = exceptional xs (y::ys) := by
  cases xs with
  | nil => rw [faces_nil,map_zero]; rfl
  | cons x xs => rw [faces_cons,map_sub,atEmpty_word,atEmpty_prepend,sub_zero]; rfl

lemma atEmpty_faces' (x : X) (xs : List X) (ys : List Y) :
    (atEmpty xs (faces ys) : Raw Z) = exceptional (x::xs) ys := by
  cases ys with
  | nil => rw [faces_nil,map_zero]; rfl
  | cons y ys =>
    rw [faces_cons,map_sub,atEmpty_word,atEmpty_prepend,sub_zero,terminal_swap]; rfl

/-- This auxiliary sign uses list length, one larger than simplex degree. -/
def parity (X : Type) : Raw X →+ Raw X :=
  FreeAbelianGroup.lift (fun xs => sign _ xs.length (word xs))

@[simp] lemma parity_word (xs : List X) :
    parity X (word xs) = sign _ xs.length (word xs) := FreeAbelianGroup.lift_apply_of _ _

lemma parity_prepend (x : X) (z : Raw X) :
    parity X (prepend x z) = - prepend x (parity X z) := by
  induction z using FreeAbelianGroup.induction_on with
  | zero => simp
  | of xs =>
    change parity X (prepend x (word xs)) = -prepend x (parity X (word xs))
    rw [prepend_word,parity_word,parity_word,List.length_cons,sign_succ,sign_natural,
      prepend_word]
  | neg _ ih => simp only [map_neg,ih]
  | add _ _ ih ik => simp only [map_add,ih,ik]; abel

lemma parity_faces (xs : List X) : parity X (faces xs) = -sign _ xs.length (faces xs) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [faces_cons,map_sub,parity_word,parity_prepend,ih,map_neg,sign_natural,
      List.length_cons,sign_succ,neg_neg,neg_neg,map_sub]

/-- Signed sum of all monotone paths. The leading vertex occurs in
every term, including when both inputs are singletons. -/
def shuffle : List X → List Y → Raw (X × Y)
  | [], _ => 0
  | _::_, [] => 0
  | x::xs, y::ys => prepend (x,y)
      (shuffle xs (y::ys) + sign _ xs.length (shuffle (x::xs) ys) + terminal xs ys)
termination_by xs ys => xs.length + ys.length

@[simp] lemma shuffle_nil (ys : List Y) : shuffle ([] : List X) ys = 0 := by rw [shuffle]

@[simp] lemma shuffle_nil' (xs : List X) : shuffle xs ([] : List Y) = 0 := by
  cases xs <;> rw [shuffle]

lemma shuffle_cons (x : X) (xs : List X) (y : Y) (ys : List Y) :
    shuffle (x::xs) (y::ys) = prepend (x,y)
      (shuffle xs (y::ys) + sign _ xs.length (shuffle (x::xs) ys) + terminal xs ys) := by
  rw [shuffle]

def left (ys : List Y) : Raw X →+ Raw (X × Y) :=
  FreeAbelianGroup.lift (fun xs => shuffle xs ys)

def rightFactor (xs : List X) : Raw Y →+ Raw (X × Y) :=
  FreeAbelianGroup.lift (fun ys => shuffle xs ys)

@[simp] lemma left_word (xs : List X) (ys : List Y) :
    left ys (word xs) = shuffle xs ys := FreeAbelianGroup.lift_apply_of _ _

@[simp] lemma rightFactor_word (xs : List X) (ys : List Y) :
    rightFactor xs (word ys) = shuffle xs ys := FreeAbelianGroup.lift_apply_of _ _

@[simp] lemma left_nil (z : Raw X) : left ([] : List Y) z = 0 := by
  induction z using FreeAbelianGroup.induction_on with
  | zero => simp
  | of xs => change left ([] : List Y) (word xs) = 0; simp
  | neg _ ih => rw [map_neg,ih,neg_zero]
  | add _ _ ih ik => rw [map_add,ih,ik,add_zero]

@[simp] lemma rightFactor_nil (z : Raw Y) : rightFactor ([] : List X) z = 0 := by
  induction z using FreeAbelianGroup.induction_on with
  | zero => simp
  | of ys => change rightFactor ([] : List X) (word ys) = 0; simp
  | neg _ ih => rw [map_neg,ih,neg_zero]
  | add _ _ ih ik => rw [map_add,ih,ik,add_zero]

lemma left_prepend (x : X) (y : Y) (ys : List Y) (z : Raw X) :
    left (y::ys) (prepend x z) = prepend (x,y)
      (left (y::ys) z + left ys (prepend x (parity X z)) + atEmpty ys z) := by
  induction z using FreeAbelianGroup.induction_on with
  | zero => simp
  | of xs =>
    change left (y::ys) (prepend x (word xs)) = prepend (x,y)
      (left (y::ys) (word xs) + left ys (prepend x (parity X (word xs))) + atEmpty ys (word xs))
    rw [prepend_word,left_word,shuffle_cons,left_word,parity_word,sign_natural,sign_natural,
      prepend_word,left_word,atEmpty_word]
  | neg _ ih => simp only [map_neg,map_add,ih]; abel
  | add _ _ ih ik => simp only [map_add,ih,ik]; abel

lemma right_prepend (x : X) (xs : List X) (y : Y) (z : Raw Y) :
    rightFactor (x::xs) (prepend y z) = prepend (x,y)
      (rightFactor xs (prepend y z) + sign _ xs.length (rightFactor (x::xs) z) +
        atEmpty xs z) := by
  induction z using FreeAbelianGroup.induction_on with
  | zero => simp
  | of ys =>
    change rightFactor (x::xs) (prepend y (word ys)) = prepend (x,y)
      (rightFactor xs (prepend y (word ys)) + sign _ xs.length (rightFactor (x::xs) (word ys)) +
        atEmpty xs (word ys))
    rw [prepend_word,rightFactor_word,shuffle_cons,rightFactor_word,rightFactor_word,
      atEmpty_word,terminal_swap ys xs]
  | neg _ ih => simp only [map_neg,map_add,ih]; abel
  | add _ _ ih ik => simp only [map_add,ih,ik]; abel

lemma left_prepend_faces (x : X) (xs : List X) (y : Y) (ys : List Y) :
    left (y::ys) (prepend x (faces xs)) = prepend (x,y)
      (left (y::ys) (faces xs) - sign _ xs.length (left ys (prepend x (faces xs))) +
        exceptional xs (y::ys)) := by
  rw [left_prepend,parity_faces,atEmpty_faces xs y,map_neg,map_neg,sign_natural,
    sign_natural,sub_eq_add_neg]

lemma right_prepend_faces (x : X) (xs : List X) (y : Y) (ys : List Y) :
    rightFactor (x::xs) (prepend y (faces ys)) = prepend (x,y)
      (rightFactor xs (prepend y (faces ys)) + sign _ xs.length (rightFactor (x::xs) (faces ys)) +
        exceptional (x::xs) ys) := by
  rw [right_prepend,atEmpty_faces' x]

/-- Switching from the sign of the degree to the sign of the length.
For the empty input the signed term vanishes regardless of the sign. -/
lemma degree_sign (xs : List X) (z : Raw Y) :
    sign _ (xs.length - 1) (rightFactor xs z) =
      - sign _ xs.length (rightFactor xs z) := by
  cases xs <;> simp

/-- Leibniz rule before killing the empty tuple. The exceptional term
is precisely the boundary of the product of two singletons. -/
theorem shuffle_boundary (xs : List X) (ys : List Y) :
    boundary _ (shuffle xs ys) =
      left ys (faces xs) + sign _ (xs.length - 1) (rightFactor xs (faces ys)) +
        exceptional xs ys := by
  match xs,ys with
  | [], ys => simp [exceptional]
  | x::xs, [] => simp [exceptional]
  | x::xs, y::ys =>
    have h₁ := shuffle_boundary xs (y::ys)
    have h₂ := shuffle_boundary (x::xs) ys
    rw [degree_sign, faces_cons y, map_sub (rightFactor xs),rightFactor_word] at h₁
    rw [List.length_cons, Nat.add_sub_cancel, faces_cons x,map_sub (left ys),left_word] at h₂
    rw [shuffle_cons,boundary_prepend,map_add (boundary _),map_add (boundary _),
      boundary_terminal,add_zero,sign_natural xs.length (boundary _),h₁,h₂,
      List.length_cons,Nat.add_sub_cancel,faces_cons x,faces_cons y,map_sub (left (y::ys)),
      map_sub (rightFactor (x::xs)),left_word,rightFactor_word,left_prepend_faces,
      right_prepend_faces,exceptional]
    simp only [map_add,map_sub,map_neg,sign_twice,
      sign_natural xs.length (prepend (x,y))]
    abel
termination_by xs.length + ys.length

end FiniteOrderTools.Refinement.Tuples
