import TransportCore.WallHeight

/-! Homogeneity of the actual bar columns and the augmented contraction. -/
noncomputable section
namespace FiniteOrderTools.Wall
open Finsupp
variable {A : Type} [Ring A] {I : Type}


open FiniteOrderTools.Refinement
variable {D : DGA A} {L : Shape D} {B : Basis I D} {n m k : ℕ}

namespace Grading
variable (J : Grading B L) {a : A} {v : Bar I A}

lemma as_slot (B : Basis I D) (i : I) (l : List I) (a : A) :
    single (i::l) a = B.put (B.gen i) (single l a) := by rw [B.put_gen,prefix_one]

lemma append_single (l : List I) (x : a ∈ L.grade n) :
    B.append (single l a) ∈ graded L J.height (J.height l+n+1) := by
  induction l with
  | nil =>
    change B.append (empty I a) ∈ _
    rw [B.append_empty,height_nil,zero_add]
    exact AddSubgroup.neg_mem _ (J.put_gr x (J.empty_gr L.unit))
  | cons i l ih =>
    rw [as_slot B i l a,B.append_gen,height_cons,
      show J.wt i+1+J.height l+n+1=J.wt i+1+(J.height l+n+1) by omega]
    exact AddSubgroup.neg_mem _ (J.put_gr (L.symm (J.gen i)) ih)

lemma append_gr (x : v ∈ graded L J.height n) :
    B.append v ∈ graded L J.height (n+1) := by
  apply column_mem
  intro l hl
  obtain ⟨h,y⟩ := degree_entry x _ hl
  simpa only [Nat.add_sub_of_le h] using J.append_single l y

def row (B : Basis I D) (l : List I) := B.diff (single l 1)

lemma row_empty (B : Basis I D) : row B [] = 0 := B.diff_base

lemma row_gr : Weights L J.height (row B) := by
  intro l
  induction l with
  | nil => rw [row_empty]; exact AddSubgroup.zero_mem _
  | cons i l ih =>
    rw [row,as_slot B i l 1,B.diff_slot,height_cons,
      show J.wt i+1+J.height l-1=J.wt i+J.height l by omega]
    apply AddSubgroup.sub_mem
    · apply AddSubgroup.sub_mem
      · apply AddSubgroup.neg_mem
        by_cases e : J.wt i = 0
        · have a := J.gen i
          rw [e] at a
          rw [L.bottom a,map_zero,AddMonoidHom.zero_apply];exact AddSubgroup.zero_mem _
        · have t := J.put_gr (L.down' (J.gen i)) (J.single_gr l L.unit)
          rwa [Nat.add_zero, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr e)] at t
      · by_cases e : J.height l = 0
        · rw [J.bottom_iff.mp e]
          change B.put _ (Basis.diff B (Basis.base I A)) ∈ _
          rw [B.diff_base,map_zero]; exact AddSubgroup.zero_mem _
        · have t := J.put_gr (L.symm (J.gen i)) ih
          rwa [show J.wt i+1+(J.height l-1)=J.wt i+J.height l by omega] at t
    · exact J.front_gr (L.symm (J.gen i)) l L.unit

lemma row_small : Decreases J.height (row B) := by
  intro l
  by_cases a : J.height l = 0
  · rw [J.bottom_iff.mp a,row_empty];exact AddSubgroup.zero_mem _
  · have t := depth (J.row_gr l)
    rwa [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr a)] at t

end Grading
end FiniteOrderTools.Wall
