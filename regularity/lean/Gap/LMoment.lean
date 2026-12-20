import Gap.LFinal
import Gap.MTrace
import Gap.ABound
import Gap.QMoment

/-!
# Scalar tests from finite alphabet and word estimates

This formulation retains the same finite trace sum on both sides.
Each dyadic power is rewritten by the matrix-word identity.
-/
noncomputable section
namespace Gap.Local
open Filter

theorem operator_moments {I : Type} [Fintype I] {p : ℕ} {M : I → Mat ℤ}
    {δ c : ℝ} (h : Letters p M δ) (hm : Moments p M c) : ATraceBound (P p M) c := by
  obtain ⟨j₀,hj⟩ := hm
  refine ⟨j₀,?_⟩
  intro J hJ
  obtain ⟨k,hk,hs⟩ := hj J hJ
  refine ⟨k,hk,?_⟩
  simpa only [ATrace,powerTrace_eq_all h] using hs

theorem from_bounds (ha : Alphabets) (ht : ∀ᶠ X in atTop, TraceBound X) :
    ScalarCriterion := by
  apply scalar_of_pairs
  intro δ c hd hd' hc
  obtain ⟨p,n,M,hn,hM,hm⟩ := all_moments ha ht hd hd' hc
  exact ⟨p,n,M,hn,hM,A_bound (P_symm hM) (P_contraction hM) hc
    (operator_moments hM hm)⟩

#print axioms from_bounds
end Gap.Local
