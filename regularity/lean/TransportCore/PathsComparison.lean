import TransportCore.PathsExpand

/-!
# Signs, first faces and terminal augmentation in the expansion

The internal signs depend on the sum of the arrow degrees and lengths.
Only a last arrow of degree zero can contribute an endpoint.
-/

noncomputable section
namespace FiniteOrderTools.Paths.Alphabet
open Wall Refinement Finsupp
open scoped Classical
variable {I K M A : Type} [AddCommGroup M] [Ring A]
  {D : DGA A} {L : Shape D} {h : I → ℕ} (E : Alphabet L K) (X : Matrix L h)
  (W : Left L M) {keep : I → Prop}

lemma prepend_sign (n : ℕ) (i : I) (a : A) (u : Chain I K M) :
    E.prepend i (sign A n a) u = sign _ n (E.prepend i a u) :=
  sign_natural n ((AddMonoidHom.eval u).comp (E.prepend i)) a

lemma expand_parity (i : I) (z : M) :
    E.parity I M (E.expand X i z) = sign _ (h i) (E.expand X i z) := by
  induction i using descending X with
  | step i ih =>
    by_cases e : h i = 0
    · rw [E.expand_zero X i e,E.parity_root,e];rfl
    rw [E.expand_step X i e,map_sum,map_sum]
    apply Finset.sum_congr rfl
    intro j hj
    obtain ⟨u,g⟩ := degree_entry (X.homogeneous i) j hj
    rw [E.parity_prepend,L.parity g,ih j hj,E.prepend_sign,sign_natural,← signs,
      ← sign_succ,show h i-1-h j+h j+1=h i by omega]

lemma expand_first (i : I) (z : M) :
    E.first W I (E.expand X i z) = E.paths X (W.attach (X.row i) z) := by
  by_cases e : h i = 0
  · rw [E.expand_zero X i e,E.first_root,Left.row_zero X i e,map_zero,AddMonoidHom.zero_apply,
      map_zero]
  rw [E.expand_step X i e,map_sum]
  have eqn := each_sum (X.row i) ((E.paths X).comp (W.atCoeff z))
  refine Eq.trans ?_ eqn.symm
  apply Finset.sum_congr rfl
  intro j _
  rw [E.first_prepend,E.expand_post,AddMonoidHom.comp_apply,W.atCoeff_single,E.paths_single]

lemma fuse_expand (keep : I → Prop) (i j : I) (a : A) (z : M) :
    E.fuse keep i a (E.expand X j z) =
      (if h j = 0 then D.e a • gate K keep i z else 0) +
         E.insert X i z (act a (X.row j)) := by
  by_cases e : h j = 0
  · rw [E.expand_zero X j e,E.fuse_root,ite_eq_left e,Left.row_zero X j e,map_zero,
      map_zero,add_zero]
  rw [ite_eq_right e,zero_add,E.expand_step X j e,map_sum]
  have eqn := each_sum (X.row j) ((E.insert X i z).comp (act a))
  refine Eq.trans ?_ eqn.symm
  apply Finset.sum_congr rfl
  intro f _
  rw [E.fuse_prepend,AddMonoidHom.comp_apply,act_single,E.insert_single]

lemma end_sum (v : Visible X keep) (i : I) (z : M) :
    ∑ j ∈ (X.row i).support, (if h j = 0 then D.e (X.row i j) • gate K keep i z else 0) = 0 := by
  by_cases a : keep i
  · by_cases e : h i = 1
    · have b : (∑ j ∈ (X.row i).support, D.e (X.row i j) • gate K keep i z) = 0 := by
        rw [← Finset.sum_smul,v.aug i a e,zero_smul]
      refine Eq.trans ?_ b
      apply Finset.sum_congr rfl
      intro j hj
      have t := low_iff.mp (X.small i) j hj
      rw [ite_eq_left (by omega)]
    apply Finset.sum_eq_zero
    intro j hj
    split
    · obtain ⟨u,g⟩ := degree_entry (X.homogeneous i) j hj
      have t := low_iff.mp (X.small i) j hj
      rw [show h i-1-h j=(h i-2)+1 by omega] at g
      rw [L.positive g,zero_smul]
    · rfl
  simp [gate,a]

lemma fuse_sum (v : Visible X keep) (i : I) (z : M) :
    ∑ j ∈ (X.row i).support, E.fuse keep i (X.row i j) (E.expand X j z) =
      E.insert X i z (extend X.row (X.row i)) := by
  simp only [E.fuse_expand X,Finset.sum_add_distrib,end_sum (K:=K) X v,zero_add]
  have eqn := each_sum (X.row i) ((E.insert X i z).comp (extend X.row))
  refine Eq.trans ?_ eqn.symm
  simp only [AddMonoidHom.comp_apply,extend_single]

lemma arrow_sum (i : I) (z : M) :
    ∑ j ∈ (X.row i).support,
      E.prepend i (D.d (X.row i j)) (E.parity I M (E.expand X j z)) =
      E.insert X i z (primary D h (X.row i)) := by
  have eqn := each_sum (X.row i) ((E.insert X i z).comp (primary D h))
  refine Eq.trans ?_ eqn.symm
  apply Finset.sum_congr rfl
  intro j _
  rw [E.expand_parity,sign_natural,AddMonoidHom.comp_apply,primary,diag_single,
    E.insert_single,AddMonoidHom.comp_apply,E.prepend_sign]

lemma expand_rest (v : Visible X keep) (i : I) (z : M) :
    E.rest keep (E.expand X i z) = 0 := by
  induction i using descending X with
  | step i ih =>
    by_cases e : h i = 0
    · rw [E.expand_zero X i e,E.rest_root]
    rw [E.expand_step X i e,map_sum]
    simp only [E.rest_prepend,Finset.sum_sub_distrib,Finset.sum_neg_distrib,E.fuse_sum X v,
      E.arrow_sum X]
    rw [Finset.sum_eq_zero (f:=fun j => E.prepend i (X.row i j) (E.rest keep (E.expand X j z)))
      (fun j hj => by rw [ih j hj,map_zero]),sub_zero,sub_eq_add_neg,← neg_add,add_comm,
      ← map_add]
    have ht : primary D h (X.row i) + extend X.row (X.row i) = 0 := X.flat i
    rw [ht,map_zero,neg_zero]

lemma expand_boundary (v : Visible X keep) (i : I) (z : M) :
    E.boundary W keep (E.expand X i z) = E.paths X (W.run X (single i z)) := by
  rw [boundary,AddMonoidHom.add_apply,AddMonoidHom.add_apply,AddMonoidHom.comp_apply,
    E.expand_first,E.expand_rest X v,add_zero,E.expand_post,E.expand_parity,
    W.run_single,map_add,E.paths_single,sign_natural,add_comm]

/-- Unsuspended path expansion, with the ordinary source-first simplex signs. -/
theorem chain_map (v : Visible X keep) (z : I →₀ M) :
    E.boundary W keep (E.paths X z) = E.paths X (W.run X z) := by
  apply each_eq ((E.boundary W keep).comp (E.paths X)) ((E.paths X).comp (W.run X))
  intro i _
  rw [AddMonoidHom.comp_apply,E.paths_single,E.expand_boundary X W v];rfl

theorem initial (i : I) (e : h i = 0) (z : M) :
    E.paths X (single i z) = root K i z := by rw [E.paths_single,E.expand_zero X i e]

end FiniteOrderTools.Paths.Alphabet
