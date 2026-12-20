import Orbit.VHilbert
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! Square sums of one contracted row, and recovery of finite real bounds. -/

noncomputable section
namespace HTOrbit.V
open ContinuousLinearMap
open scoped ENNReal Classical

variable {ι : Type}

/-- The product row is the coordinate vector obtained by applying the adjoint. -/
theorem low_row_sum (v : H ι) {P : H ι →L[ℝ] H ι} (hP : ‖P‖ ≤ 1) :
    (∑' b : ι, ENNReal.ofReal ((inner ℝ v (P (δ b))) ^ 2)) ≤
      ENNReal.ofReal (‖v‖ ^ 2) := by
  have he (b : ι) : inner ℝ v (P (δ b)) = adjoint P v b := by
    rw [← adjoint_inner_left, inner_δ]
  simp_rw [he]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) (sq_summable (adjoint P v)),
    sq_tsum]
  apply ENNReal.ofReal_le_ofReal
  apply pow_le_pow_left₀ (norm_nonneg _)
  have h : ‖adjoint P‖ ≤ 1 := by simpa only [LinearIsometryEquiv.norm_map] using hP
  simpa only [one_mul] using (adjoint P).le_of_opNorm_le h v

theorem low_sum_finite (v : ι → ℝ) (p : ι → Prop) {C : ℝ}
    (h : (∑' i : ι, if p i then 0 else ENNReal.ofReal ((v i) ^ 2)) ≤ ENNReal.ofReal C)
    (hC : 0 ≤ C) (F : Finset ι) (hF : ∀ i ∈ F, ¬ p i) :
    (∑ i ∈ F, (v i) ^ 2) ≤ C := by
  apply (ENNReal.ofReal_le_ofReal_iff hC).mp
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
  refine le_trans ?_ ((ENNReal.sum_le_tsum F).trans h)
  exact Finset.sum_le_sum fun i hi => le_of_eq (ite_eq_right (hF i hi)).symm

end HTOrbit.V
