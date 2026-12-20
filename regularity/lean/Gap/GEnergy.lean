import Gap.GDelta
import Gap.GLimit

/-!
# The interval frame and its localized Haar difference

At frequencies N ≥ 1 a vector supported on [-3,3] sees the entire
difference. On general vectors the diagonal difference dominates the
localized energy. Both forms use real inner products.
-/
noncomputable section
namespace Gap
open MeasureTheory
open scoped InnerProductSpace

theorem C_comm (N : ℝ) (x y : H) : C N x y = C N y x := by
  unfold C
  refine congrArg (N * ·) (integral_congr_ae ?_)
  exact Filter.Eventually.of_forall fun _ => mul_right_comm _ _ _

theorem C_add_left (N : ℝ) (x y z : H) :
    C N (x+y) z = C N x z + C N y z := by
  simp_rw [C,inner_add_left,mul_add,add_mul]
  rw [integral_add (C_integrable_all N x z) (C_integrable_all N y z),mul_add]

theorem C_smul_left (N a : ℝ) (x y : H) :
    C N (a • x) y = a * C N x y := by
  have eq (u : ℝ) : cut u * ⟪a • x,haarℓ N u⟫_ℝ * ⟪y,haarℓ N u⟫_ℝ =
      a * (cut u * ⟪x,haarℓ N u⟫_ℝ * ⟪y,haarℓ N u⟫_ℝ) := by
    rw [real_inner_smul_left]
    ring
  simp_rw [C,eq]
  rw [integral_const_mul]
  exact mul_left_comm _ _ _

theorem C_nonneg {N : ℝ} (hN : 0 < N) (x : H) : 0 ≤ C N x x := by
  refine mul_nonneg hN.le (integral_nonneg fun u => ?_)
  rw [mul_assoc]
  exact mul_nonneg (le_max_left _ _) (mul_self_nonneg _)

theorem C_eq_right {N : ℝ} (hN : 1 ≤ N) (x y : H)
    (hy : ∀ᵐ t : ℝ, 3 < |t| → y t = 0) :
    C N x y = B (2*N) x y - B N x y := by
  rw [C_comm, C_eq hN y x hy, B_comm (2*N), B_comm N]

#print axioms tendsto_B
#print axioms C_le
#print axioms C_eq
#print axioms C_moment_integrable
end Gap
