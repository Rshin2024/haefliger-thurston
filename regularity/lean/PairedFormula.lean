import PairedCorner

/-! The homotopy operator and its two components on a normalized
basis term. It will be extended right-linearly over constants. -/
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


def residual (X : Matrix (shape G) h) (A : Contraction α) (F : Link I J G) (P : G → G)
    (i : I) (v : List G) :=
  aim X J F (atList i v - atList i (v.map P)) - (bulk X A).d (corner F P i v)

def formula (X : Matrix (shape G) h) (A : Contraction α) (n : ℕ) (F : Link I J G)
    (P : G → G) (i : I) (v : List G) :=
  vertical A X n (aim X J F (atList i (v.map P))) + corner F P i v +
    improve A X n (residual X A F P i v)

def next (X : Matrix (shape G) h) (A : Contraction α) (n : ℕ)
    (F : Link I J G) (P : G → G) : Link I J G := extendPlan (formula X A n F P)

lemma next_right (X : Matrix (shape G) h) (A : Contraction α) (n : ℕ)
    (F : Link I J G) (P : G → G) : Right (next X A n F P) := plan_right _

lemma diff_gr (P : G → G) (e : h i+v.length=n+1) :
    atList i v - atList i (v.map P) ∈ graded (shape G) h n :=
  AddSubgroup.sub_mem _ (list_degree _ e) (list_degree _ (by rw [List.length_map,e]))

namespace Ready
variable (u' : Ready X A F n) (P : G → G)
include u'

lemma residual_gr (e : h i+v.length=n+1) :
    residual X A F P i v ∈ graded (shape G) (totalHeight h l) n :=
  AddSubgroup.sub_mem _ (u'.target (diff_gr _ e)) ((bulk X A).grade (u'.corner_gr P e))

lemma residual_cycle (e : h i+v.length=n+1) : (bulk X A).d (residual X A F P i v) = 0 := by
  rw [residual,map_sub,u'.closed (diff_gr _ e),Matrix.square,sub_zero]

lemma residual_old (e : h i+v.length=n+1) (b : h i < k) :
    residual X A F P i v ∈ low (Normal G) (old h) k :=
  AddSubgroup.sub_mem _ (u'.kept (diff_gr _ e)
    (AddSubgroup.sub_mem _ (leaf_low b _) (leaf_low b _)))
    (frozen A X _ _ (u'.corner_protect P e b))

lemma formula_gr (e : h i+v.length=n+1) :
    formula X A n F P i v ∈ graded (shape G) (totalHeight h l) (n+1) := by
  have a : h i+(v.map P).length=n+1 := by rw [List.length_map,e]
  exact AddSubgroup.add_mem _ (AddSubgroup.add_mem _
    (vertical_grade A X (u'.target (list_degree _ a))) (u'.corner_gr P e))
    (improve_grade A X (u'.residual_gr P e))

lemma formula_old (e : h i+v.length=n+1) (b : h i < k) :
    formula X A n F P i v ∈ low (Normal G) (old h) k := by
  have a : h i+(v.map P).length=n+1 := by rw [List.length_map,e]
  exact AddSubgroup.add_mem _ (AddSubgroup.add_mem _
    (vertical_protected A X n (u'.kept (list_degree _ a) (leaf_low b _)))
    (u'.corner_protect P e b)) (improve_old A X n (u'.residual_old P e b))

lemma formula_eq (e : h i+v.length=n+1) :
    (bulk X A).d (formula X A n F P i v) = aim X J F (atList i v) := by
  have a := list_degree (G:=G) h (v:=v.map P) (i:=i) (n:=n) (by rw [List.length_map,e])
  rw [formula,map_add,map_add,vertical_fill _ _ (u'.target a) (u'.closed a),
    improve_fill _ _ (u'.residual_gr P e) (u'.residual_cycle P e),residual,map_sub]
  abel

end Ready
end HaefligerThurston.Wall.Tuples.Paired
