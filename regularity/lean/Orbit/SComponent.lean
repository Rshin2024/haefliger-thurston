import Orbit.SBase

/-! A coordinate with a uniform lower bound for the rectangular frequency grid. -/
namespace HTOrbit.S

theorem inner_basis (d : Shape) (j : I d) (z : E d) :
    inner ℝ (basis j) z = z j := by
  simp [basis, EuclideanSpace.inner_single_left]

theorem component (d : Shape) (z : E d) :
    ∃ j : I d, ‖z‖ ≤ (d.n : ℝ) * |z j| ∧ |z j| ≤ ‖z‖ := by
  obtain ⟨j, _, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun i : I d => |z i|) Finset.univ_nonempty
  have hcoord (i : I d) : |z i| ≤ ‖z‖ := by
    rw [← Real.norm_eq_abs]
    exact PiLp.norm_apply_le z i
  refine ⟨j, ?_, hcoord j⟩
  by_cases hz : z = 0
  · simp [hz]
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hz)
  calc
    ‖z‖ * ‖z‖ = ∑ i, (z i)^2 := by rw [← sq, EuclideanSpace.real_norm_sq_eq]
    _ ≤ ∑ _ : I d, |z j| * ‖z‖ := by
      refine Finset.sum_le_sum fun i hi => ?_
      rw [← sq_abs, sq]
      exact mul_le_mul (hmax i hi) (hcoord i) (abs_nonneg _) (abs_nonneg _)
    _ = (d.n : ℝ) * |z j| * ‖z‖ := by simp [I, mul_assoc]

end HTOrbit.S
