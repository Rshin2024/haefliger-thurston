import Disproof.GManyHomology
import FiniteDirect.AboveSing
import Mathlib.AlgebraicTopology.SingularSet

/-! # Independent classes in ordinary integral singular homology -/
noncomputable section
namespace HTFamily.G
open CategoryTheory FiniteOrderTools.FiniteGerms

/-- The affine restrictions in the strip model are precisely the pullbacks
of continuous simplices in the singular simplicial set. -/
private def singularIso (Y : Type) [TopologicalSpace Y] :
    (Above.sing Y).simplicial ≅ TopCat.toSSet.obj (TopCat.of Y) :=
  NatIso.ofComponents (fun n => ((TopCat.of Y).toSSetObjEquiv n).symm.toIso)
    (fun _ => rfl)

/-- Transport the independent classes through the simplicial isomorphism. -/
theorem singular_many {Y : Type} [TopologicalSpace Y] {k : ℕ}
    (h : HTNegative.Reverse.ManyCycles (Above.sing Y) k) :
    ∃ v : (ℕ → Bool) → ↥((TopCat.toSSet.obj (TopCat.of Y)).homology
        (ModuleCat.of ℤ ℤ) (k+1)), LinearIndependent ℤ v := by
  obtain ⟨v,hv⟩ := HTNegative.Reverse.many_homology (Above.sing Y) k h
  let e := ((SSet.homologyFunctor (ModuleCat.of ℤ ℤ) (k+1)).mapIso
    (singularIso Y)).toLinearEquiv
  exact ⟨e ∘ v, (e.toLinearMap.linearIndependent_iff_of_injOn e.injective.injOn).mpr hv⟩

end HTFamily.G
