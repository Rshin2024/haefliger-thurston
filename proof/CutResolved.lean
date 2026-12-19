import CutRemove

/-! Desuspension with the sign opposite cut deletion and the
ordinary module differential on each one-cut component. -/
noncomputable section
namespace HaefligerThurston.Cut
open Wall Paths Refinement Refinement.Tuples Finsupp Telescope
variable {I B A M N : Type} [Ring A] [AddCommGroup M] [AddCommGroup N]
    {D : DGA A} {L : Shape D} {h : I → ℕ} {n m k r : ℕ}
    {X : Matrix L h} {W : Left L M} {l : List B} {i : I}

lemma remove_low {x : Col B I A} (a : x ∈ low A (degree h) (n+1)) :
    remove x ∈ low A (height h) n := by
  rw [low_iff]
  intro p hp
  have t := low_iff.mp a _ (mem_remove.mp hp)
  rw [degree_embed] at t
  exact Nat.lt_of_succ_lt_succ t

lemma remove_grade {x : Col B I A} (a : x ∈ graded L (degree h) n) :
    remove x ∈ graded L (height h) (n-1) := by
  apply column_mem
  rintro ⟨l,i⟩ e
  cases l with
  | nil => rw [remove_nil];exact AddSubgroup.zero_mem _
  | cons b l =>
    rw [remove_cons]
    obtain ⟨u,t⟩ := degree_entry a _ e
    apply single_degree _ _ _ t
    dsimp only [height,degree,List.length_cons] at *
    omega

lemma remove_total (W : Left L M) {x : Col B I M} (a : x ∈ W.totalGrade (degree h) n) :
    remove x ∈ W.totalGrade (height h) (n-1) := by
  apply each_mem
  rintro ⟨l,i⟩ e
  cases l with
  | nil => rw [remove_nil];exact AddSubgroup.zero_mem _
  | cons b l =>
    rw [remove_cons]
    obtain ⟨u,t⟩ := W.entry a _ e
    apply W.single_grade _ t
    dsimp only [height,degree,List.length_cons] at *
    omega

def cutRow (X : Matrix L h) (p : Index B I) := -remove (row X (embed p))

lemma cuts_small (X : Matrix L h) : Decreases (height (B:=B) h) (cutRow X) := by
  intro p
  have e := (small X) (embed p)
  rw [degree_embed] at e
  exact AddSubgroup.neg_mem _ (remove_low e)

lemma cuts_weights (X : Matrix L h) : Weights L (height (B:=B) h) (cutRow X) := by
  intro p
  have e := homogeneous X (embed p)
  rw [degree_embed,Nat.add_sub_cancel] at e
  exact AddSubgroup.neg_mem _ (remove_grade e)

def cutD (X : Matrix L h) := total D (height (B:=B) h) (cutRow X)

lemma cutD_one (X : Matrix L h) (p : Index B I) (a : A) :
    cutD X (remove (single (embed p) a)) = -remove (diff X (single (embed p) a)) := by
  rw [cutD,remove_embed,total_single,diff,total_single,map_add,remove_embed,remove_act,
    degree_embed,sign_succ,single_neg,cutRow,map_neg,neg_add,neg_neg]

lemma cutD_empty (X : Matrix L h) (i : I) (a : A) :
    cutD X (remove (single (([]:List B),i) a)) = -remove (diff X (single ([],i) a)) := by
  rw [remove_nil,map_zero,←line_one _ i a,diff_formula X [],faces_nil,map_zero,
    AddMonoidHom.zero_apply,zero_add,remove_line,neg_zero]

lemma cut_chain (X : Matrix L h) (x : Col B I A) :
    cutD X (remove x) = -remove (diff X x) := by
  refine column_eq (z:=x) ((cutD X).comp remove) (-(remove.comp (diff X))) ?_
  rintro ⟨l,i⟩ _
  cases l with
  | nil => exact cutD_empty X i _
  | cons b l => exact cutD_one X ((b,l),i) _

def resolved (X : Matrix L h) (B : Type) : Matrix L (height (B:=B) h) where
  row := cutRow X
  small := cuts_small X
  homogeneous := cuts_weights X
  flat p := by
    change cutD X (-remove (row X (embed p))) = 0
    rw [map_neg,cut_chain,flat,map_zero,neg_zero,neg_zero]

end HaefligerThurston.Cut
