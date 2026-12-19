import PairedClasses

/-! Extract the lifted cycle and the witnessing chain. -/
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


lemma class_map {f : Col I G →+ Col J G} (e : Right f) {u v : Col I G}
    (a : classes u = classes v) : classes (f u) = classes (f v) := by
  apply sub_eq_zero.mp
  rw [←map_sub,←map_sub]
  exact zeroed e (by rw [map_sub,a,sub_self])

theorem cone_results (E : Extension X l) (u : classes (E.bulk.d w) = classes (prior J x)) :
    classes (E.matrix.d (forth h w)) = 0 ∧
      classes (E.compare (forth h w)) - classes x = classes (X.d (-back w)) := by
  have f := class_map (forth_right h) u
  have g := class_map back_right u
  rw [E.recovery,map_sub,new_old,new_old,new_new,zero_sub,map_neg,map_zero,
    neg_eq_zero,←E.matrix_d] at f
  rw [E.recovery,map_sub,old_old,old_new,sub_zero,old_old,map_add] at g
  refine ⟨f,?_⟩
  rw [map_neg,map_neg,←g]
  abel

end HaefligerThurston.Wall.Tuples.Paired
