import Disproof.AManyLinear
import FiniteDirect.StripHomology

/-! Independent integral cycles give independent classes in simplicial homology. -/
noncomputable section
namespace HTNegative.Many
open M CategoryTheory FiniteOrderTools.Strip

private theorem independent_short {R : Type} [Ring R]
    {A : ModuleCat.{0} R} (S : ShortComplex (ModuleCat.{0} R))
    (iso : A ≅ S.homology) (z : Branch → S.X₂) (hz : ∀ b, S.g (z b) = 0)
    (h : ∀ (l : ℕ) (t : Fin l → Branch), Function.Injective t →
      ∀ (a : Fin l → ℤ) (i : Fin l), a i ≠ 0 →
      ∀ w : S.X₁, S.f w ≠ ∑ j, a j • z (t j)) :
    ∃ v : Branch → A, LinearIndependent ℤ v := by
  let c : Branch → LinearMap.ker S.g.hom := fun b => ⟨z b, hz b⟩
  let L := LinearMap.range S.moduleCatToCycles
  let e : (LinearMap.ker S.g.hom ⧸ L) ≃ₗ[R] A :=
    (iso ≪≫ S.moduleCatHomologyIso).toLinearEquiv.symm
  refine ⟨fun b => e (L.mkQ (c b)), ?_⟩
  apply independent
  intro l t ht a i hi he
  have hq : L.mkQ (∑ j, a j • c (t j)) = 0 := by
    apply e.injective
    simpa only [map_sum, map_zsmul, map_zero] using he
  have hr : (∑ j, a j • c (t j)) ∈ L := (Submodule.Quotient.mk_eq_zero L).mp hq
  obtain ⟨w,hw⟩ := hr
  apply h l t ht a i hi w
  have hh := congrArg (LinearMap.ker S.g.hom).subtype hw
  simp only [map_sum, map_zsmul] at hh
  exact hh

/-- The finite nonboundary test in the strip model gives a Cantor-indexed
linearly independent family in Mathlib's integral simplicial homology. -/
theorem independent_classes (X : FiniteOrderTools.Strip.Obj)
    (h : ∃ z : Branch → X.Ch 2, (∀ b, X.d 1 (z b) = 0) ∧
      ∀ (l : ℕ) (t : Fin l → Branch), Function.Injective t →
        ∀ (a : Fin l → ℤ) (i : Fin l), a i ≠ 0 →
          ∀ w : X.Ch 3, X.d 2 w ≠ ∑ j, a j • z (t j)) :
    ∃ v : Branch → ↥(X.simplicial.homology (ModuleCat.of ℤ ℤ) 2),
      LinearIndependent ℤ v := by
  obtain ⟨z,hz,hn⟩ := h
  rw [show (X.simplicial.homology (ModuleCat.of ℤ ℤ) 2).isModule =
      AddCommGroup.toIntModule ↥(X.simplicial.homology (ModuleCat.of ℤ ℤ) 2) from
    Subsingleton.elim _ _]
  apply independent_short (X.complex.sc' 3 2 1)
    (X.complex.homologyIsoSc' 3 2 1 (ComplexShape.prev_eq' _ rfl)
      (ComplexShape.next_eq' _ rfl)) (fun b => X.compare 2 (z b))
  · intro b
    change X.complex.d 2 1 (X.compare 2 (z b)) = 0
    rw [X.compare_d (z b), hz, map_zero]
  · intro l t ht a i hi
    change ∀ w : X.complex.X 3, X.complex.d 3 2 w ≠ ∑ j, a j • X.compare 2 (z (t j))
    intro w hw
    obtain ⟨v,rfl⟩ := (X.compare 3).surjective w
    apply hn l t ht a i hi v
    apply (X.compare 2).injective
    simpa only [X.compare_d, map_sum, map_zsmul] using hw

end HTNegative.Many
