import Family.MManyDefs
import Family.AInterface
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Data.Finsupp.SMul

/-! A real bar cocycle isolating one summand detects the entire integral combination. -/
noncomputable section
namespace HTFamily.Many
open M

variable {d : ℕ}

private def evalArray (ω : Maps d → Maps d → ℝ) : ArrayTwo d →+ ℝ :=
  Finsupp.liftAddHom fun x => (smulAddHom ℤ ℝ).flip (ω x.1 x.2)

private lemma evalArray_edge (ω : Maps d → Maps d → ℝ) (a b : Maps d) :
    evalArray ω (arrEdge a b) = ω a b := by
  rw [arrEdge, evalArray, Finsupp.liftAddHom_apply_single, AddMonoidHom.flip_apply,
    smulAddHom_apply, one_smul]

theorem obstruction {k l : ℕ} {w : Fin k → ℤ} {z : Fin l → ℤ} {F G : Fin l → Maps d}
    (i : Fin l) (hi : z i ≠ 0) (ω : Maps d → Maps d → ℝ) (hω : CCocycle ω)
    (hne : ω (F i) (G i) ≠ ω (G i) (F i))
    (hz : ∀ j, j ≠ i → ω (F j) (G j) = ω (G j) (F j))
    (he : ArrFills (∑ j, z j • arrTorus (F j) (G j)) k w) : False := by
  obtain ⟨a, b, c, hu, he⟩ := he
  have hb (j : Fin k) : evalArray ω (arrBd (a j) (b j) (c j)) = 0 := by
    simp only [arrBd, map_sub, map_add, evalArray_edge]
    rw [sub_add_eq_add_sub, add_comm (ω (b j) (c j)),
      ← hω _ _ _ (hu j).1 (hu j).2.1 (hu j).2.2, add_sub_cancel_right, sub_self]
  have ht := congrArg (evalArray ω) he
  simp only [map_sum, map_zsmul, hb, smul_zero, Finset.sum_const_zero, arrTorus, map_sub,
    evalArray_edge] at ht
  rw [Finset.sum_eq_single i] at ht
  · rw [zsmul_eq_mul] at ht
    exact mul_ne_zero (Int.cast_ne_zero.mpr hi) (sub_ne_zero.mpr hne) ht
  · intro j _ hji
    rw [hz j hji, sub_self, smul_zero]
  · intro h
    exact (h (Finset.mem_univ i)).elim

end HTFamily.Many
