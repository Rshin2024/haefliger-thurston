import PairedCancel

/-! After subtracting the boundary of the one edge correction the
whole residual has positive coefficient dimension. -/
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

variable {P Q : Palette I G} (step : Step X P Q)

variable (g : Ready X A F n) (M : Matched h l F n Q)
    (t : i ∈ P.tag) (s : P.inside v) (b' : last v=1) (c : h i + v.length=n+1)


include g in
lemma corner_res (e : h i + v.length = n) (p : G → G) :
    (bulk X A).d (corner F p i (v++[1])) + sign _ n (jump F p i v) ∈
      low (Normal G) (totalHeight h l) n := by
  rw [corner,List.dropLast_concat]
  by_cases q : v = []
  · subst v
    simp [jump,normal,Refinement.Tuples.normalize,at_empty]
  have f := List.length_pos_iff.mpr q
  have y : F (atList i (normal v)) ∈ graded (shape G) (totalHeight h l) n :=
    g.degree (m:=n-1) (by omega) (list_degree _ (by rw [normal_length];omega))
  have t : (bulk X A).d (F (atList i (normal v))) ∈ low (Normal G) (totalHeight h l) n := by
    have a := depth ((bulk X A).grade y)
    rw [show n-1+1=n by omega] at a
    exact a
  rw [correction (bulk X A) _ _ y,jump,add_assoc,←map_add,sub_add_sub_cancel,sub_self,
    map_zero,add_zero]
  exact act_low _ t

lemma corner_calculation {V : Type} [AddCommGroup V] {L : AddSubgroup V}
    {a b c d : V} (u : a ∈ L) (e : b - d ∈ L) (t : c+d ∈ L) : a-b-c ∈ L := by
  have h := L.sub_mem u (L.add_mem e t)
  convert h using 1
  abel

include step M t g in
lemma residual_snoc (e : h i + v.length = n) (a : P.inside v) :
    residual X A F P.P.f i (v++[1]) ∈ low (Normal G) (totalHeight h l) n := by
  rw [residual,aim_val]
  apply corner_calculation _ (cancellation step g M t e a) (corner_res g e P.P.f)
  by_cases q : v = []
  · subst v
    simp [P.P.one]
  · have f := List.length_pos_iff.mpr q
    have l' : h i < n := by omega
    rw [map_sub,atList,atList,prior_single,prior_single]
    apply AddSubgroup.sub_mem
    · exact single_low _ (show totalHeight h l (i,none)<n by simpa [totalHeight,ht,Bridge.rank] using l')
    · exact single_low _ (show totalHeight h l (i,none)<n by simpa [totalHeight,ht,Bridge.rank] using l')

end HaefligerThurston.Wall.Tuples.Paired
