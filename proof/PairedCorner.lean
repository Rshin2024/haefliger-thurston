import PairedImprove

/-! Round the vertices of a normalized tuple, retaining the single
edge between its last-face normalization factors. -/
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


def corner (F : Link I J G) (P : G → G) (i : I) (v : List G) :=
  Wall.act (edge (last v.dropLast) (P (last v.dropLast)))
    (F (atList i (normal v.dropLast)))

lemma corner_fixed (F : Link I J G) (P : G → G) (i : I) (v : List G)
    (e : P (last v.dropLast) = last v.dropLast) : corner F P i v = 0 := by
  rw [corner,e,edge,simplex_degenerate (.repeated ..),act_zero]

lemma subdegree (e : h i+v.length=n+1) :
    atList i (normal v.dropLast) = 0 ∨
      ∃ m, m+1=n ∧ atList i (normal v.dropLast) ∈ graded (shape G) h m := by
  by_cases q : v.length ≤ 1
  · left
    have c : (normal v.dropLast).length=0 := by rw [normal_length,List.length_dropLast];omega
    rw [List.length_eq_zero_iff.mp c,at_empty]
  · exact .inr ⟨n-1,by omega,list_degree _ (by rw [normal_length,List.length_dropLast];omega)⟩

lemma leaf_low (b : h i < k) (v : List G) :
    atList i v ∈ low (Normal G) h k := single_low _ b

lemma Ready.corner_gr (u : Ready X A F n) (P : G → G) (e : h i+v.length=n+1) :
    corner F P i v ∈ graded (shape G) (totalHeight h l) (n+1) := by
  rcases subdegree e with q|⟨m,w,f⟩
  · rw [corner,q,map_zero,map_zero];exact AddSubgroup.zero_mem _
  · exact edge_grade _ _ (u.degree w f)

lemma Ready.corner_protect (u : Ready X A F n) (P : G → G) (e : h i+v.length=n+1)
    (b : h i < k) : corner F P i v ∈ low (Normal G) (old h) k := by
  rcases subdegree e with q|⟨m,w,f⟩
  · rw [corner,q,map_zero,map_zero];exact AddSubgroup.zero_mem _
  · exact act_low _ (u.filtered w f (leaf_low b _))

lemma Ready.corner_low (u : Ready X A F n) (P : G → G) (e : h i+v.length=n+1) :
    corner F P i v ∈ low (Normal G) (totalHeight h l) (n+1) := by
  rcases subdegree e with q|⟨m,w,f⟩
  · rw [corner,q,map_zero,map_zero];exact AddSubgroup.zero_mem _
  · exact act_low _ (depth (u.degree w f))

end HaefligerThurston.Wall.Tuples.Paired
