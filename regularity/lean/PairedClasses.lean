import PairedBuild

/-! Constant-right coinvariants on the actual modules. -/
noncomputable section
namespace HaefligerThurston.Wall.Tuples.Paired
open Finsupp hiding some
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open Tensor Relative
variable {G I J : Type} [Group G] {h : I → ℕ} {l : J → ℕ}
    {p q n m k r : ℕ} {X : Matrix (shape G) h} {Y : Matrix (shape G) l}
    {x : Col I G} {y : Col J G} {z : Col (I × J) G}

open Bridge

open Coords
open scoped Classical
variable {i : I} {v u : List G} {a b : G}

variable {α : Mark Y} {A : Contraction α} {F : Link I J G} {w : Total I J G}


def translations (I G : Type) [Group G] : Translations G (Col I G) where
  op := shift
  one := move_one
  mul a b x := (move_twice a b x).symm

abbrev Classes (I G : Type) [Group G] := (translations I G).Coinv

def classes : Col I G →+ Classes I G := (translations I G).q

lemma shifted (a : G) (x : Col I G) : classes (shift a x) = classes x :=
  sub_eq_zero.mp (by
    rw [←map_sub]
    exact ((translations I G).q_zero _).mpr (AddSubgroup.subset_closure ⟨a,x,rfl⟩))

lemma zeroed {f : Col I G →+ Col J G} (e : Right f) (a : classes x = 0) :
    classes (f x) = 0 :=
  RightLinear.preserves_zero (α:=translations I G) (β:=translations J G) e a

lemma back_right : Right (back (G:=G) (I:=I) (J:=J)) :=
  fun g z => back_act (simplex [g]) z

lemma forth_right (h : I → ℕ) : Right (forth h (G:=G) (J:=J)) :=
  fun g z => forth_act h (simplex [g]) z

lemma compare_right (E : Extension X l) : Right E.compare :=
  fun g z => E.commutes z (simplex [g])

lemma matrix_right (X : Matrix (shape G) h) : Right X.d :=
  fun g z => Acyclic.shift_all X g z

lemma drop_right (X : Matrix (shape G) h) (A : Contraction α)
    (U : Net G) (B : Finset (G × G)) (n : ℕ) :
    Right (Net.preceding X A B n U) := by
  cases n with
  | zero => intro _ _;simp [Net.preceding]
  | succ n => exact (Net.holds X A B _ n).right

lemma cone_classes (X : Matrix (shape G) h) (A : Contraction α)
    (U : Net G) (B : Finset (G × G)) (a : x ∈ graded (shape G) h n)
    (e : classes (X.d x) = 0) :
    classes ((bulk X A).d (Net.build X A B n U x)) = classes (prior J x) := by
  have g := congrArg classes (Net.equation X A B U a)
  rwa [map_add,zeroed (drop_right X A U B n) e,add_zero] at g

end HaefligerThurston.Wall.Tuples.Paired
