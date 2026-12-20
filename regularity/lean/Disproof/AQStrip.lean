import FiniteDirect.StripHomology
import Disproof.AQCast

/-! Extension of integral strip chains to Mathlib's rational simplicial chain complex. -/
noncomputable section
namespace HTNegative.Many
open CategoryTheory FiniteOrderTools.Strip

variable (X : Obj) {k : ℕ}

abbrev qcomplex := X.simplicial.chainComplex (ModuleCat.of ℚ ℚ)

private def qchainIso (k : ℕ) :
    ModuleCat.of ℚ (X.simplex k →₀ ℚ) ≅ (qcomplex X).X k :=
  (ModuleCat.finsuppCoconeIsColimit ℚ ℚ (X.simplex k)).coconePointUniqueUpToIso
    (X.simplicial.isColimitChainComplexXCofan (ModuleCat.of ℚ ℚ) k)

/-- The canonical rational chain comparison on each set of simplices. -/
def qcompare (k : ℕ) : (X.simplex k →₀ ℚ) ≃ₗ[ℚ] (qcomplex X).X k :=
  (qchainIso X k).toLinearEquiv

private lemma qcompare_single (x : X.simplex k) :
    qcompare X k (Finsupp.single x 1) =
      (X.simplicial.ιChainComplex (R := ModuleCat.of ℚ ℚ) x) (1 : ℚ) := by
  have e := (ModuleCat.finsuppCoconeIsColimit ℚ ℚ (X.simplex k)).comp_coconePointUniqueUpToIso_hom
    (X.simplicial.isColimitChainComplexXCofan (ModuleCat.of ℚ ℚ) k) (Discrete.mk x)
  exact congrArg (fun f => f.hom (1 : ℚ)) e

private lemma qcompare_gen (x : X.simplex k) :
    qcompare X k (qc (X.gen x)) =
      (X.simplicial.ιChainComplex (R := ModuleCat.of ℚ ℚ) x) (1 : ℚ) := by
  rw [Obj.gen, qc_single, Int.cast_one, qcompare_single]

private lemma qcompare_d_gen (x : X.simplex (k+1)) :
    (qcomplex X).d (k+1) k (qcompare X (k+1) (qc (X.gen x))) =
      qcompare X k (qc (X.d k (X.gen x))) := by
  rw [Obj.d_gen, map_sum, map_sum]
  simp only [map_zsmul, qcompare_gen]
  have e := X.simplicial.ιChainComplex_d (ModuleCat.of ℚ ℚ) (n := k) x
  have h := congrArg (fun f => f.hom (1 : ℚ)) e
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_sum,
    LinearMap.sum_apply, ModuleCat.hom_smul, LinearMap.smul_apply, Obj.face_formula] at h
  exact h

/-- Casting the coefficients preserves the alternating face differential. -/
theorem qcompare_d (z : X.Ch (k+1)) :
    (qcomplex X).d (k+1) k (qcompare X (k+1) (qc z)) =
      qcompare X k (qc (X.d k z)) := by
  rw [Obj.expand z]
  simp only [map_sum, map_zsmul, qcompare_d_gen]

end HTNegative.Many
