import BridgeExtended

/-! Coordinates in the extension. The extra sign identifies its
quotient with a suspension using the convention D(y,sx)=(dy+φx,-sdx). -/
noncomputable section
namespace HaefligerThurston.Wall.Tuples.Bridge
open Finsupp hiding some
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open Tensor Relative
variable {G I J : Type} [Group G] {h : I → ℕ} {l : J → ℕ}
    {p q n m k r : ℕ} {X : Matrix (shape G) h} {Y : Matrix (shape G) l}
    {x : Col I G} {y : Col J G} {z : Col (I × J) G}

variable {w : Col (I × Option J) G}


def prior (J : Type) : Col I G →+ Col (I × Option J) G := insertAt none

def target (h : I → ℕ) : Col (I × J) G →+ Col (I × Option J) G :=
  liftAddHom (fun t => (sign _ (h t.1)).comp (singleAddHom (t.1,some t.2)))

def back : Col (I × Option J) G →+ Col I G :=
  liftAddHom (fun t => match t.2 with
    | none => singleAddHom t.1
    | some _ => 0)

def forth (h : I → ℕ) : Col (I × Option J) G →+ Col (I × J) G :=
  liftAddHom (fun t => match t.2 with
    | none => 0
    | some j => (sign _ (h t.1)).comp (singleAddHom (t.1,j)))

lemma prior_single (J : Type) (i : I) (v : Normal G) :
    prior J (single i v) = single (i,none) v := insert_single _ _ _

lemma target_single (h : I → ℕ) (i : I) (j : J) (v : Normal G) :
    target h (single (i,j) v) = sign _ (h i) (single (i,some j) v) := by
  rw [target,liftAddHom_apply_single];rfl

lemma back_none (J : Type) (i : I) (v : Normal G) :
    back (single (i,(none:Option J)) v) = single i v := by rw [back,liftAddHom_apply_single];rfl

lemma back_some (i : I) (j : J) (v : Normal G) :
    back (single (i,some j) v) = 0 := by rw [back,liftAddHom_apply_single];rfl

lemma forth_none (h : I → ℕ) (J : Type) (i : I) (v : Normal G) :
    forth h (single (i,(none:Option J)) v) = 0 := by rw [forth,liftAddHom_apply_single];rfl

lemma forth_some (h : I → ℕ) (i : I) (j : J) (v : Normal G) :
    forth h (single (i,some j) v) = sign _ (h i) (single (i,j) v) := by
  rw [forth,liftAddHom_apply_single];rfl

lemma old_old (J : Type) (x : Col I G) : back (prior J x) = x := by
  induction x using Finsupp.induction with
  | zero => simp
  | single_add i u _ _ _ ih => rw [map_add,map_add,ih,prior_single,back_none]

lemma new_old (l : I → ℕ) (J : Type) (x : Col I G) : forth l (prior J x) = 0 := by
  induction x using Finsupp.induction with
  | zero => simp
  | single_add i u _ _ _ ih => rw [map_add,map_add,ih,prior_single,forth_none,add_zero]

end HaefligerThurston.Wall.Tuples.Bridge
