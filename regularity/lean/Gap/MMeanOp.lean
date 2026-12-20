import Gap.Base

/-! # Finite averages of operators on real L²

Averages are taken over the given indices, retaining multiplicities.
The empty average is zero, consistently with the scalar convention.
-/

noncomputable section
namespace Gap
open MeasureTheory Filter
open scoped InnerProductSpace

variable {I J : Type} [Fintype I] [Fintype J]

def meanOp (A : I → Op) : Op :=
  (Fintype.card I : ℝ)⁻¹ • ∑ i, A i

theorem meanOp_apply (A : I → Op) (x : H) :
    meanOp A x = (Fintype.card I : ℝ)⁻¹ • ∑ i, A i x := by
  rw [meanOp, smul_apply, sum_apply]

theorem meanOp_apply_rep_ae (A : I → Op) (x : H) (F : I → ℝ → ℝ)
    (h : ∀ i, ⇑(A i x) =ᵐ[volume] F i) :
    ∀ᵐ y ∂volume, meanOp A x y = avg (fun i => F i y) := by
  have hh : ∀ᵐ y ∂volume, ∀ i, A i x y = F i y := ae_all_iff.mpr h
  rw [meanOp_apply]
  filter_upwards [Lp.coeFn_smul ((Fintype.card I : ℝ)⁻¹) (∑ i, A i x),
    Lp.coeFn_fun_finsetSum Finset.univ (fun i => A i x), hh] with y hs ht hy
  rw [hs, Pi.smul_apply, ht, smul_eq_mul, avg, div_eq_mul_inv, mul_comm]
  simp only [hy]

theorem meanOp_contraction (A : I → Op) (h : ∀ i (x : H), ‖A i x‖ ≤ ‖x‖) (x : H) :
    ‖meanOp A x‖ ≤ ‖x‖ := by
  have hpos : 0 ≤ (Fintype.card I : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
  rw [meanOp_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg hpos]
  calc
    _ ≤ (Fintype.card I : ℝ)⁻¹ * ∑ _i : I, ‖x‖ :=
      mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
        (Finset.sum_le_sum fun i _ => h i x)) hpos
    _ ≤ ‖x‖ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
      by_cases hI : (Fintype.card I : ℝ) = 0
      · rw [hI, mul_zero, zero_mul]
        exact norm_nonneg _
      · rw [inv_mul_cancel₀ hI, one_mul]

theorem inner_meanOp_left (A : I → Op) (x y : H) :
    ⟪meanOp A x, y⟫_ℝ = avg (fun i => ⟪A i x, y⟫_ℝ) := by
  rw [meanOp_apply, real_inner_smul_left, sum_inner, avg, div_eq_mul_inv, mul_comm]

theorem inner_meanOp_right (A : I → Op) (x y : H) :
    ⟪x, meanOp A y⟫_ℝ = avg (fun i => ⟪x, A i y⟫_ℝ) := by
  rw [meanOp_apply, real_inner_smul_right, inner_sum, avg, div_eq_mul_inv, mul_comm]

theorem meanOp_mul (A : I → Op) (B : J → Op) :
    meanOp A * meanOp B = meanOp (fun i : I × J => A i.1 * B i.2) := by
  rw [meanOp, meanOp, meanOp, smul_mul_assoc, mul_smul_comm, smul_smul,
    Fintype.card_prod, Nat.cast_mul, mul_inv_rev, mul_comm ((Fintype.card J : ℝ)⁻¹),
    Fintype.sum_prod_type, Finset.sum_mul]
  simp only [Finset.mul_sum]

theorem meanOp_equiv (e : I ≃ J) (A : J → Op) : meanOp (fun i => A (e i)) = meanOp A := by
  rw [meanOp, meanOp, Fintype.card_congr e, Equiv.sum_comp e]

end Gap
