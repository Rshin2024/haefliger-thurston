import WallRelativeMatrix

/-! Fill cycles in the new resolution by projection, a lift, and a
kernel primitive on the same collection of rows. -/
noncomputable section
namespace HaefligerThurston.Wall.Tuples
open Finsupp HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples Tensor
variable {G B I J : Type} [Monoid G] [Monoid B]
    {h : I → ℕ} {l : J → ℕ} {n m r k q p : ℕ}
    {X : Matrix (shape G) l} {Y : Matrix (shape B) h}
    {φ : Map (shape G) (shape B)}

namespace Relative
variable {U V : Type} [AddCommGroup U] [AddCommGroup V]
    {x : Col (I × J) G} {z : Col J G} {y : Col I B} {i : I} {j : J}
    (b : Relative φ X)

variable {g : I × J → Col (I × J) G}

variable {Y : Matrix (shape B) h} (u : Y.Filler)

def seed (n : ℕ) := b.place.comp ((u.value n).comp b.drop)

lemma seed_value (n : ℕ) (x : Col (I × J) G) :
    b.seed u n x = b.place (u.value n (b.drop x)) := rfl

lemma seed_grade (a : x ∈ graded (shape G) (ht h l) n) :
    b.seed u n x ∈ graded (shape G) (ht h l) (n+1) :=
  b.place_grade (u.fits _ _ (b.drop_grade a))

def defect (n : ℕ) := AddMonoidHom.id _ - (b.matrix Y).d.comp (b.seed u n)

lemma defect_value (n : ℕ) (x : Col (I × J) G) :
    b.defect u n x = x - (b.matrix Y).d (b.seed u n x) := rfl

lemma defect_grade (a : x ∈ graded (shape G) (ht h l) n) :
    b.defect u n x ∈ graded (shape G) (ht h l) n := by
  rw [defect_value];exact AddSubgroup.sub_mem _ a ((b.matrix Y).grade (b.seed_grade u a))

lemma defect_kernel (a : x ∈ graded (shape G) (ht h l) n) (c : (b.matrix Y).d x = 0)
    (e : Matrix.Reduced (ringData G) (ht h l) x) : b.drop (b.defect u n x) = 0 := by
  have t : Y.d (b.drop x) = 0 := by rw [←projected,c,map_zero]
  rw [defect_value,map_sub,projected,seed_value,drop_place,
    u.fills _ _ (b.drop_grade a) t ((b.reduced_iff _ _).mpr e),sub_self]

def fill : (b.matrix Y).Filler where
  value n := b.seed u n + (b.correct h (b.matrix Y).row (n+1)).comp (b.defect u n)
  fits n x a := by
    rw [AddMonoidHom.add_apply,AddMonoidHom.comp_apply]
    exact AddSubgroup.add_mem _ (b.seed_grade u a)
      (b.correct_grade (b.matrix Y).small (b.matrix Y).homogeneous (b.defect_grade u a) _)
  fills n x a c e := by
    have w : (b.matrix Y).d (b.defect u n x) = 0 := by
      rw [defect_value,map_sub,c,Matrix.square,sub_zero]
    have t := (b.lifted Y (n+2)).solve (b.defect_grade u a) (Nat.lt_succ_self _)
      (source_depth (b.defect_grade u a)) (b.defect_kernel u a c e) w
    rw [AddMonoidHom.add_apply,AddMonoidHom.comp_apply,map_add]
    exact (congrArg ((b.matrix Y).d (b.seed u n x) + ·) t).trans (add_sub_cancel _ _)

end Relative
end HaefligerThurston.Wall.Tuples
