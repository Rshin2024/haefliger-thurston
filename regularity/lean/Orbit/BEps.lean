import Orbit.BEpsBase
import Mathlib.LinearAlgebra.Determinant

/-! Contracting one alternating index against a matrix produces its determinant. -/
noncomputable section
namespace HTOrbit.B

variable {d : Shape}

/-- Expand each row of a matrix in the coordinate vectors. -/
theorem eps_expand (M : _root_.Matrix (I d) (I d) ℝ) :
    (∑ q : I d → I d, eps q * ∏ i : I d, M i (q i)) = M.det := by
  let e : I d → I d → ℝ := fun i j => if i = j then 1 else 0
  let f := (_root_.Matrix.detRowAlternating (n := I d) (R := ℝ)).toMultilinearMap
  have rows : (fun i => ∑ j : I d, M i j • e j) = (fun i => M i) := by
    funext i j
    simp [Finset.sum_apply, e]
  calc
    _ = ∑ q : I d → I d, f (fun i => M i (q i) • e (q i)) := by
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [f.map_smul_univ (fun i => M i (q i)) (fun i => e (q i)), smul_eq_mul, mul_comm]
      rfl
    _ = f (fun i => ∑ j : I d, M i j • e j) :=
      (f.map_sum (α := fun _ => I d) (fun i j => M i j • e j)).symm
    _ = M.det := by rw [rows]; rfl

theorem eps_contract (A : Matrix d) (j : I d → I d) :
    (∑ q : I d → I d, eps q * ∏ i : I d, (A (basis (q i))) (j i)) = A.det * eps j := by
  let b := PiLp.basisFun 2 ℝ (I d)
  let M := LinearMap.toMatrix b b A.toLinearMap
  let P := _root_.Matrix.of fun i k : I d => if j i = k then (1 : ℝ) else 0
  have entry (i k : I d) : (P * M) i k = A (basis k) (j i) := by
    simp only [P, _root_.Matrix.mul_apply, _root_.Matrix.of_apply, ite_mul,
      one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [show M = LinearMap.toMatrix b b A.toLinearMap from rfl, LinearMap.toMatrix_apply]
    simp only [b, PiLp.basisFun_repr, PiLp.basisFun_apply]
    rfl
  calc
    _ = ∑ q : I d → I d, eps q * ∏ i : I d, (P * M) i (q i) := by simp only [entry]
    _ = (P * M).det := eps_expand (P * M)
    _ = A.det * eps j := by
      rw [_root_.Matrix.det_mul, mul_comm, show M.det = A.det from LinearMap.det_toMatrix b _]
      rfl

end HTOrbit.B
