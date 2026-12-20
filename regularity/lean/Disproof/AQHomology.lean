import Disproof.AQStrip
import Disproof.AQShort

/-! Finite denominator clearing transfers the independent integral cycles
to the rational simplicial chain complex. -/
noncomputable section
namespace HTNegative.Many
open CategoryTheory FiniteOrderTools.Strip

theorem q_independent_classes (X : Obj)
    (h : ∃ z : Branch → X.Ch 2, (∀ b, X.d 1 (z b) = 0) ∧
      ∀ (l : ℕ) (t : Fin l → Branch), Function.Injective t →
        ∀ (a : Fin l → ℤ) (i : Fin l), a i ≠ 0 →
          ∀ w : X.Ch 3, X.d 2 w ≠ ∑ j, a j • z (t j)) :
    ∃ v : Branch → ↥(X.simplicial.homology (ModuleCat.of ℚ ℚ) 2),
      LinearIndependent ℚ v := by
  obtain ⟨z, hz, hn⟩ := h
  suffices ∃ v : Branch → ↥(X.simplicial.homology (ModuleCat.of ℚ ℚ) 2),
      LinearIndependent ℤ v by
    obtain ⟨v, hv⟩ := this
    exact ⟨v, q_independent hv⟩
  apply q_independent_short ((qcomplex X).sc' 3 2 1)
    ((qcomplex X).homologyIsoSc' 3 2 1 (ComplexShape.prev_eq' _ rfl)
      (ComplexShape.next_eq' _ rfl)) (fun b => qcompare X 2 (qc (z b)))
  · intro b
    change (qcomplex X).d 2 1 (qcompare X 2 (qc (z b))) = 0
    rw [qcompare_d X (z b), hz, map_zero, map_zero]
  · intro l t ht a i hi
    change ∀ w : (qcomplex X).X 3, (qcomplex X).d 3 2 w ≠
      ∑ j, a j • qcompare X 2 (qc (z (t j)))
    intro w hw
    obtain ⟨v, rfl⟩ := (qcompare X 3).surjective w
    obtain ⟨n, hn', y, hy⟩ := qc_clear v
    apply hn l t ht (fun j => n * a j) i (mul_ne_zero hn' hi) y
    apply qc_injective
    apply (qcompare X 2).injective
    rw [← qcompare_d X, hy, map_zsmul, map_zsmul, hw, Finset.smul_sum, map_sum, map_sum]
    exact Finset.sum_congr rfl fun j _ => by
      rw [map_zsmul, map_zsmul, mul_smul]

end HTNegative.Many
