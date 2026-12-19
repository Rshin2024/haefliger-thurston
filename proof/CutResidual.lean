import CutPrior

/-! The leading homotopy identity on a single ordered symbol. -/
noncomputable section
namespace HaefligerThurston.Cut
open Wall Paths Refinement Refinement.Tuples Finsupp Telescope
variable {I B A M N : Type} [Ring A] [AddCommGroup M] [AddCommGroup N]
    {D : DGA A} {L : Shape D} {h : I → ℕ} {n m k r : ℕ}
    {X : Matrix L h} {W : Left L M} {l : List B} {i : I}

variable [Fintype B]
namespace Division
variable (P : Division W B) (X : Matrix L h)

lemma liftH_prior (l : List B) (i : I) {x : Col B I M}
    (a : x ∈ over M (prior h (l,i))) : P.liftH h x ∈ over M (prior h (l,i)) := by
  apply over_image a
  rintro ⟨f,j⟩ e z
  rw [liftH_one]
  exact over_one _ e

lemma insert_prior (l : List B) (i : I) (b : B) {x : Col B I M}
    (a : x ∈ over M (prior h (l,i))) : P.insert I b x ∈ over M (prior h (l,i)) := by
  apply over_image a
  rintro ⟨f,j⟩ e z
  rw [insert_one]
  exact over_one _ (extra _ _ b e)

lemma track_mod (l : List B) (i : I) (z : M) :
    run W X B (P.liftH h (single (l,i) z)) +
      P.liftH h (run W X B (single (l,i) z)) -
      single (l,i) (z - ∑ b, P.S b z) ∈ over M (prior h (l,i)) := by
  rw [P.run_liftH X,P.formula,add_assoc,add_sub_cancel_left]
  exact AddSubgroup.add_mem _ (off W X i l _) (P.liftH_prior _ _ (off W X i l _))

lemma insert_mod (b : B) (l : List B) (i : I) (z : M) :
    run W X B (P.insert I b (single (l,i) z)) +
      P.insert I b (run W X B (single (l,i) z)) -
      single (l,i) (P.S b z) ∈ over M (prior h (l,i)) := by
  rw [P.run_insert X,add_assoc,add_assoc,add_assoc,add_sub_cancel_left]
  have c := new_cut (h:=h) l i b
  apply AddSubgroup.add_mem _ (over_one _ c)
  apply AddSubgroup.add_mem
  · apply over_iff.mpr
    intro j hj
    have t := over_iff.mp (off W X i (b::l) (P.S b z)) j hj
    dsimp only [prior,List.length_cons] at *
    omega
  · exact AddSubgroup.add_mem _ (over_one _ c) (P.insert_prior _ _ _ (off W X i l _))

lemma inserts_mod (l : List B) (i : I) (z : M) :
    (∑ b, run W X B (P.insert I b (single (l,i) z))) +
      (∑ b, P.insert I b (run W X B (single (l,i) z))) -
      single (l,i) (∑ b, P.S b z) ∈ over M (prior h (l,i)) := by
  have t : single (l,i) (∑ b, P.S b z) = ∑ b, single (l,i) (P.S b z) :=
    map_sum (singleAddHom _) _ _
  rw [t,←Finset.sum_add_distrib,←Finset.sum_sub_distrib]
  exact sum_mem fun b _ => P.insert_mod X b _ _ _

theorem residual (l : List B) (i : I) (z : M) :
    (P.retreat X).q (single (l,i) z) ∈ over M (prior h (l,i)) := by
  have t := AddSubgroup.neg_mem _
    (AddSubgroup.add_mem _ (P.track_mod X l i z) (P.inserts_mod X l i z))
  change single _ _ - run W X B (P.totalH h (single (l,i) z)) -
    P.totalH h (run W X B (single (l,i) z)) ∈ _
  rw [P.totalH_val,P.totalH_val,map_add,map_sum]
  rw [single_sub] at t
  convert t using 1
  abel

end Division
end HaefligerThurston.Cut
