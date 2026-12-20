import PairedReady

/-! Solve every cycle globally, using a positive-coefficient
primitive whenever the cycle already has positive coefficients. -/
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

variable (A : Contraction α) (X : Matrix (shape G) h)
def improve (n : ℕ) (z : Total I J G) :=
  let y := horizontal (bulk X A) n z
  y + vertical A X n (z - (bulk X A).d y)

lemma improve_zero (n : ℕ) : improve A X n 0 = 0 := by
  simp only [improve,horizontal_zero,map_zero,sub_zero,vertical_zero,add_zero]

lemma improve_grade (a : w ∈ graded (shape G) (totalHeight h l) n) :
    improve A X n w ∈ graded (shape G) (totalHeight h l) (n+1) := by
  have e := horizontal_degree (bulk X A) a n
  exact AddSubgroup.add_mem _ e
    (vertical_grade A X (AddSubgroup.sub_mem _ a ((bulk X A).grade e)))

lemma improve_old (n : ℕ) (a : w ∈ low (Normal G) (old h) k) :
    improve A X n w ∈ low (Normal G) (old h) k := by
  have e := horizontal_keeps _ (frozen A X) a n
  exact AddSubgroup.add_mem _ e (vertical_protected A X n
    (AddSubgroup.sub_mem _ a (frozen A X _ _ e)))

theorem improve_fill (a : w ∈ graded (shape G) (totalHeight h l) n)
    (e : (bulk X A).d w = 0) : (bulk X A).d (improve A X n w) = w := by
  let z := horizontal (bulk X A) n w
  have s : w - (bulk X A).d z ∈ graded (shape G) (totalHeight h l) n :=
    AddSubgroup.sub_mem _ a ((bulk X A).grade (horizontal_degree _ a _))
  have c : (bulk X A).d (w - (bulk X A).d z) = 0 := by
    rw [map_sub,Matrix.square,e,sub_zero]
  change (bulk X A).d (z + vertical A X n _) = _
  rw [map_add,vertical_fill A X s c,add_sub_cancel]

theorem improve_exact (a : w ∈ graded (shape G) (totalHeight h l) n)
    (u : w ∈ low (Normal G) (totalHeight h l) n) (e : (bulk X A).d w = 0) :
    improve A X n w = horizontal (bulk X A) n w := by
  dsimp only [improve]
  have y : (bulk X A).d (horizontal (bulk X A) n w) = w := horizontal_fill _ a le_rfl u e
  rw [y,sub_self,vertical_zero,add_zero]

theorem improve_low (a : w ∈ graded (shape G) (totalHeight h l) n)
    (u : w ∈ low (Normal G) (totalHeight h l) n) (e : (bulk X A).d w = 0) :
    improve A X n w ∈ low (Normal G) (totalHeight h l) (n+1) := by
  rw [improve_exact A X a u e]
  exact low_mono (Nat.le_succ n) (horizontal_low _ u _)

end HaefligerThurston.Wall.Tuples.Paired
