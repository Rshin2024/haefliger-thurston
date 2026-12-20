import PairedAim

/-! Lower-degree data needed at an arbitrary height, with no
negative chain groups at the start. -/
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


structure Ready (X : Matrix (shape G) h) (A : Contraction α) (F : Link I J G) (n : ℕ) :
    Prop where
  right : Right F
  degree : ∀ {x m}, m+1=n → x ∈ graded (shape G) h m →
    F x ∈ graded (shape G) (totalHeight h l) n
  filtered : ∀ {x k m}, m+1=n → x ∈ graded (shape G) h m →
    x ∈ low (Normal G) h k → F x ∈ low (Normal G) (old h) k
  exact_on : ∀ {x m}, m+1=n → x ∈ graded (shape G) h m → X.d x=0 →
    (bulk X A).d (F x) = prior J x

lemma ready_zero (X : Matrix (shape G) h) (A : Contraction α) : Ready X A 0 0 where
  right g x := by simp
  degree h := by omega
  filtered h := by omega
  exact_on h := by omega

namespace Ready
variable (a' : Ready X A F n)
include a'

lemma target (e : x ∈ graded (shape G) h n) :
    aim X J F x ∈ graded (shape G) (totalHeight h l) n := by
  rw [aim_val]
  apply AddSubgroup.sub_mem
  · exact prior_grade _ e
  · cases n with
    | zero => rw [Matrix.d,total_bottom X.small e,map_zero];exact AddSubgroup.zero_mem _
    | succ m => exact a'.degree (m:=m) rfl (X.grade e)

lemma closed (e : x ∈ graded (shape G) h n) : (bulk X A).d (aim X J F x) = 0 := by
  rw [aim_val,map_sub,Extension.keep]
  cases n with
  | zero => rw [Matrix.d,total_bottom X.small e,map_zero,map_zero,map_zero,sub_zero]
  | succ m => rw [a'.exact_on (m:=m) rfl (X.grade e) (X.square _),sub_self]

lemma kept (e : x ∈ graded (shape G) h n) (f : x ∈ low (Normal G) h k) :
    aim X J F x ∈ low (Normal G) (old h) k := by
  rw [aim_val]
  apply AddSubgroup.sub_mem
  · exact insert_old _ f
  · cases n with
    | zero => rw [Matrix.d,total_bottom X.small e,map_zero];exact AddSubgroup.zero_mem _
    | succ m => exact a'.filtered (m:=m) rfl (X.grade e) (total_low _ X.small f)

end Ready
end HaefligerThurston.Wall.Tuples.Paired
