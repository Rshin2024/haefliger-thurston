import PairedAdvance

/-! Dependence of the zero-dimensional part only on the rounded
tuple, provided the residual is positive-dimensional. -/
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


structure Rounding (G : Type) [Group G] where
  f : G → G
  one : f 1 = 1
  idem : ∀ x, f (f x) = f x

namespace Rounding
variable (P : Rounding G)
lemma twice (v : List G) : (v.map P.f).map P.f = v.map P.f := by
  rw [List.map_map]
  exact List.map_congr_left fun _ _ => P.idem _

lemma at_end (v : List G) : last (v.map P.f) = P.f (last v) := by
  cases v with
  | nil => exact P.one.symm
  | cons a l => rw [last_map,last,List.getLastD_cons]

lemma last_one (e : last v = 1) : last (v.map P.f) = 1 := by rw [at_end,e,P.one]

lemma corner_map (F : Link I J G) (i : I) (v : List G) :
    corner F P.f i (v.map P.f) = 0 := by
  apply corner_fixed
  rw [←List.map_dropLast,at_end,P.idem]

lemma residual_map (X : Matrix (shape G) h) (A : Contraction α) (F : Link I J G)
    (i : I) (v : List G) : residual X A F P.f i (v.map P.f) = 0 := by
  rw [residual,twice,sub_self,map_zero,corner_map,map_zero,sub_zero]

lemma representative (X : Matrix (shape G) h) (A : Contraction α) (n : ℕ) (F : Link I J G)
    (i : I) (e : last v = 1) :
    next X A n F P.f (atList i (v.map P.f)) =
      vertical A X n (aim X J F (atList i (v.map P.f))) := by
  rw [next,extend_norm _ _ (P.last_one e),recipe]
  split
  · rw [formula,twice,corner_map,residual_map,improve_zero,add_zero,add_zero]
  · rename_i u
    rw [at_removed i u,map_zero,vertical_zero]

end Rounding

lemma Ready.same (t : Ready X A F n) (P : Rounding G) (u : last v = 1) (e : h i+v.length=n+1)
    (c : residual X A F P.f i v ∈ low (Normal G) (totalHeight h l) n) :
    next X A n F P.f (atList i v) - next X A n F P.f (atList i (v.map P.f)) ∈
      low (Normal G) (totalHeight h l) (n+1) := by
  by_cases w : Clear v
  · rw [P.representative X A n F i u,next,extend_norm _ _ u,recipe,ite_eq_left w,
      formula,add_assoc,add_sub_cancel_left]
    exact AddSubgroup.add_mem _ (t.corner_low _ e)
      (improve_low A X (t.residual_gr _ e) c (t.residual_cycle _ e))
  · rw [at_removed i w,atList,←induced_simplex,removed_zero w,map_zero,map_zero,single_zero,
      map_zero,sub_self]
    exact AddSubgroup.zero_mem _

end HaefligerThurston.Wall.Tuples.Paired
