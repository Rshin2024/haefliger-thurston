import Pair.Profile
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! # Transposed measurements and the normalized frequency direction -/
noncomputable section
namespace HTPair.Local

lemma inner_trans {d : Shape} (A : Matrix d) (u v : E d) :
    inner ℝ u (trans A v) = inner ℝ (A u) v := by
  have he : trans A v = ContinuousLinearMap.adjoint A v := by
    ext i
    change inner ℝ v (A (basis i)) = (ContinuousLinearMap.adjoint A v) i
    rw [← ContinuousLinearMap.adjoint_inner_left]
    simp [basis, EuclideanSpace.inner_single_right]
  rw [he, ContinuousLinearMap.adjoint_inner_right]

lemma inner_freq {d : Shape} (q : Freq d) :
    inner ℝ (unit d q) q.val = ‖q.val‖ := by
  have hp : 0 < ‖q.val‖ := zero_lt_one.trans_le (norm_freq q).1
  rw [unit, real_inner_smul_left, real_inner_self_eq_norm_sq,
    sq, inv_mul_cancel_left₀ hp.ne']

lemma norm_unit {d : Shape} (q : Freq d) : ‖unit d q‖ = 1 := by
  have hp : 0 < ‖q.val‖ := zero_lt_one.trans_le (norm_freq q).1
  rw [unit, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le), inv_mul_cancel₀ hp.ne']

end HTPair.Local
