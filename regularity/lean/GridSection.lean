import GridDifferences
import WallAugmentation

/-! A natural representative before killing the adjacent repetitions.
Only the empty simplex requires a separate augmentation term. -/
noncomputable section
namespace HaefligerThurston.Diagram.Grid
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open HaefligerThurston.AffinePlot.Stairs
variable {X Y V Ω : Type} {n m k : ℕ}

lemma defect (l : List X) : normalize X (word l) - word l ∈ degenerateChains X := by
  induction l with
  | nil => rw [on_word,differences,sub_self];exact AddSubgroup.zero_mem _
  | cons x l ih =>
    cases l with
    | nil => rw [on_word,differences,sub_self];exact AddSubgroup.zero_mem _
    | cons y l =>
      have a := prepend_degenerate x ih
      have b := prepend_degenerate y ih
      rw [map_sub,prepend_word] at a b
      have c := AddSubgroup.add_mem _ b (degenerate_word (.repeated y l))
      rw [sub_add_cancel] at c
      rw [on_pair,sub_right_comm]
      exact AddSubgroup.sub_mem _ a c

lemma indistinguishable (l : List X) : q X (normalize X (word l)) = simplex l := by
  apply sub_eq_zero.mp
  rw [simplex,←map_sub]
  exact (QuotientAddGroup.eq_zero_iff _).mpr (removed_degenerate (defect l))

def raw (X : Type) : Normal X →+ Raw X :=
  QuotientAddGroup.lift _ (normalize X - liftEmpty X X) (by
    have u : degenerateChains X ≤ (liftEmpty X X).ker := by
      apply (AddSubgroup.closure_le _).mpr
      rintro _ ⟨l,e,rfl⟩
      apply AddMonoidHom.mem_ker.mpr
      cases e <;> exact liftEmpty_cons _ _
    apply (AddSubgroup.closure_le _).mpr
    rintro z (rfl|e)
    · apply AddMonoidHom.mem_ker.mpr
      rw [AddMonoidHom.sub_apply,on_word,differences,liftEmpty_nil,sub_self]
    · apply AddMonoidHom.mem_ker.mpr
      rw [AddMonoidHom.sub_apply,zero_group e,AddMonoidHom.mem_ker.mp (u e),sub_self])

lemma raw_q (z : Raw X) : raw X (q X z) = normalize X z - liftEmpty X X z := rfl

lemma raw_cons (x : X) (l : List X) : raw X (simplex (x::l)) = normalize X (word (x::l)) := by
  rw [simplex,raw_q,liftEmpty_cons,sub_zero]

theorem restored (z : Normal X) : q X (raw X z) = z := by
  induction z using normal_induction with
  | zero => simp
  | neg _ ih => rw [map_neg,map_neg,ih]
  | add _ _ ih ik => rw [map_add,map_add,ih,ik]
  | init x l => rw [raw_cons,indistinguishable]

lemma raw_maps (f : X → Y) (z : Normal X) :
    reindex f (raw X z) = raw Y (induced f z) := by
  induction z using normal_induction with
  | zero => simp
  | neg _ ih => rw [map_neg,map_neg,map_neg,map_neg,ih]
  | add _ _ ih ik => rw [map_add,map_add,map_add,map_add,ih,ik]
  | init x l => rw [raw_cons,maps,induced_simplex,List.map_cons,raw_cons]

lemma removes_empty [AddCommGroup V] (f : Raw X →+ V) (e : f (word []) = 0)
    (x : Raw X) : f (liftEmpty X X x) = 0 := by
  induction x using FreeAbelianGroup.induction_on with
  | zero => simp
  | neg _ ih => rw [map_neg,map_neg,ih,neg_zero]
  | add _ _ ih ik => rw [map_add,map_add,ih,ik,add_zero]
  | of l =>
    change f (liftEmpty X X (word l)) = 0
    cases l <;> simp [e]

theorem commute [AddCommGroup V] (f : Raw X →+ V) (e : f (word []) = 0)
    (x : Normal X) : f (raw X (d X x)) = f (boundary X (raw X x)) := by
  induction x using normal_induction with
  | zero => simp
  | neg _ ih => simp only [map_neg,ih]
  | add _ _ ih ik => simp only [map_add,ih,ik]
  | init x l =>
    rw [raw_cons,boundary_word_map,simplex,d_q,boundary_word,raw_q,map_sub,removes_empty f e,
      sub_zero]

end HaefligerThurston.Diagram.Grid
