import Ortho.Singular
import Ortho.Boundary
import Result.Exact

/-! The BO formulation inherits the integral singular homology statement. -/

noncomputable section
namespace RegularityProfile.Ortho
open Cardinal CategoryTheory

theorem exact_homology (n r : ℕ) (hn : 1 ≤ n) (hr : 2 ≤ r)
    (h : 1 ≤ (r : ℕ∞)) :
    (∀ i : ℕ, 0 < i → i < n + max 2 ((n-1)/(r-1)+1) →
      CategoryTheory.Limits.IsZero ((TopCat.toSSet.obj (TopCat.of (BOFiber r h n))).homology
        (ModuleCat.of ℤ ℤ) i)) ∧
    Module.rank ℤ ↥((TopCat.toSSet.obj (TopCat.of (BOFiber r h n))).homology
      (ModuleCat.of ℤ ℤ) (n + max 2 ((n-1)/(r-1)+1))) = 2 ^ ℵ₀ := by
  obtain ⟨lo,rk⟩ := RegularityProfile.exact_homology n r hn hr h
  let j (i : ℕ) := singularIso (ModuleCat.of ℤ ℤ) i (atOrder n r h).symm
  exact ⟨fun i hi hk => (lo i hi hk).of_iso (j i), (j _).toLinearEquiv.rank_eq.trans rk⟩

end RegularityProfile.Ortho
