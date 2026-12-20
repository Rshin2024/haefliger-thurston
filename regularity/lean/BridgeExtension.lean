import BridgeHeights

/-! Recover the quotient differential and comparison from the
differential on the total cone. -/
noncomputable section
namespace HaefligerThurston.Wall.Tuples.Bridge
open Finsupp hiding some
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open Tensor Relative
variable {G I J : Type} [Group G] {h : I → ℕ} {l : J → ℕ}
    {p q n m k r : ℕ} {X : Matrix (shape G) h} {Y : Matrix (shape G) l}
    {x : Col I G} {y : Col J G} {z : Col (I × J) G}

variable {w : Col (I × Option J) G}


structure Extension (X : Matrix (shape G) h) (l : J → ℕ) where
  bulk : Matrix (shape G) (ht h (rank l))
  keep : ∀ x, bulk.d (prior J x) = prior J (X.d x)

namespace Extension
variable (E : Extension X l)

def compare := back.comp (E.bulk.d.comp (target h))
def newD := -((forth h).comp (E.bulk.d.comp (target h)))

lemma compare_val (z : Col (I × J) G) : E.compare z = back (E.bulk.d (target h z)) := rfl
lemma newD_val (z : Col (I × J) G) : E.newD z = -forth h (E.bulk.d (target h z)) := rfl

lemma formula (z : Col (I × J) G) :
    E.bulk.d (target h z) = prior J (E.compare z) - target h (E.newD z) := by
  rw [compare_val,newD_val,map_neg,sub_neg_eq_add,decompose]

lemma recovery (w : Col (I × Option J) G) :
    E.bulk.d w =
      prior J (X.d (back w) + E.compare (forth h w)) - target h (E.newD (forth h w)) := by
  conv_lhs => rw [←decompose h w,map_add,E.keep,E.formula]
  rw [map_add,add_sub_assoc]

lemma square (z : Col (I × J) G) : E.newD (E.newD z) = 0 := by
  have d := E.bulk.square (target h z)
  rw [E.formula,map_sub,E.keep,E.formula] at d
  have t := congrArg (forth h) d
  simpa only [map_sub,new_old,new_new,map_zero,zero_sub,neg_neg] using t

lemma chain (z : Col (I × J) G) : X.d (E.compare z) = E.compare (E.newD z) := by
  have d := E.bulk.square (target h z)
  rw [E.formula,map_sub,E.keep,E.formula] at d
  have t := congrArg (back (I:=I) (J:=J)) d
  simpa only [map_sub,old_old,old_new,map_zero,sub_zero,sub_eq_zero] using t

lemma homogeneous (a : z ∈ graded (shape G) (ht h l) n) :
    E.compare z ∈ graded (shape G) h n :=
  back_grade (E.bulk.grade (target_grade a))

lemma lower (a : z ∈ graded (shape G) (ht h l) n) :
    E.newD z ∈ graded (shape G) (ht h l) (n-1) :=
  AddSubgroup.neg_mem _ (forth_grade (E.bulk.grade (target_grade a)))

end Extension
end HaefligerThurston.Wall.Tuples.Bridge
