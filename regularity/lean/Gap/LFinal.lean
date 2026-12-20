import Gap.LChoose
import Gap.MMean

/-!
# From a low-frequency estimate for pair products to the scalar criterion

Use the entire family of ordered pairs. The hypotheses on letters give
the required near-identity matrices directly. This retains the norm
estimate on the self-adjoint average and all index multiplicities.
-/
noncomputable section
namespace Gap

variable {δ e c : ℝ} {I : Type} [Fintype I] [Nonempty I] {p : ℕ} {M : I → Mat ℤ}

/-- The operator in the power trace, realized on arbitrary representatives. -/
def Local.actions (h : Letters p M δ) : Local.Acts δ (P p M) where
  I := I × I
  A i := actor p M i.1 i.2
  det i := actor_det h i.1 i.2
  near i := actor_near h i.1 i.2
  contraction := P_contraction h
  value := P_apply_rep_ae h

theorem scalar_step (he : 0 < e) (hc : 1 ≤ c) (hce : 6 / c ≤ e)
    (h : Letters p M δ) (hP : AConclusion (P p M) c) :
    Nonempty (ScalarData δ e) :=
  Local.to_scalar he hc hce (Local.actions h) hP

/-- The spectral estimate may use a different finite alphabet at every
requested neighborhood and tolerance. -/
theorem scalar_of_pairs (h : ∀ δ c : ℝ, 0 < δ → δ ≤ 1/10 → 1 ≤ c →
    ∃ (p n : ℕ) (M : Fin n → Mat ℤ), 0 < n ∧ Letters p M δ ∧ AConclusion (P p M) c) :
    ScalarCriterion := by
  apply scalar_of_low
  intro δ c hd hd' hc
  obtain ⟨p,n,M,hn,hM,hP⟩ := h δ c hd hd' hc
  let _ : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  exact ⟨P p M,⟨Local.actions hM⟩,hP⟩

#print axioms scalar_step
#print axioms scalar_of_pairs

end Gap
