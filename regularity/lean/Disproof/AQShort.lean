import Disproof.AManyLinear
import FiniteDirect.StripHomology

/-! Integer nonboundary tests in a rational short complex give integral independence. -/
noncomputable section
namespace HTNegative.Many
open CategoryTheory

theorem q_independent_short {A : ModuleCat.{0} ℚ} (S : ShortComplex (ModuleCat.{0} ℚ))
    (iso : A ≅ S.homology) (z : Branch → S.X₂) (hz : ∀ b, S.g (z b) = 0)
    (h : ∀ (l : ℕ) (t : Fin l → Branch), Function.Injective t →
      ∀ (a : Fin l → ℤ) (i : Fin l), a i ≠ 0 →
      ∀ w : S.X₁, S.f w ≠ ∑ j, a j • z (t j)) :
    ∃ v : Branch → A, LinearIndependent ℤ v := by
  let c : Branch → LinearMap.ker S.g.hom := fun b => ⟨z b, hz b⟩
  let L := LinearMap.range S.moduleCatToCycles
  let e : (LinearMap.ker S.g.hom ⧸ L) ≃ₗ[ℚ] A :=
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

end HTNegative.Many
