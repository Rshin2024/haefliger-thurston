import Orbit.BBase
import Orbit.BEps
import Orbit.BTensorCore

/-! # Determinant covariance in all tensor slots -/
noncomputable section
namespace HTOrbit.B

variable {d : Shape}

/-- Contract the row choices after distributing the common pullback matrix. -/
theorem coeff_pull (A : Matrix d) (β : I d → Ind d) :
    (∑ α : I d → Ind d, coeff α * tensorEntry A α β) = A.det ^ d.d * coeff β := by
  unfold coeff
  rw [tensorEntry_contract]
  calc
    _ = ∏ l : Fin d.d, A.det * eps (fun i => β i l) := by
      exact Finset.prod_congr rfl fun l _ => eps_contract A (fun i => β i l)
    _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]

/-- The same matrix acts in each of the d covariant slots, contributing
one determinant per slot. This also holds for singular matrices. -/
theorem detCup_pull (A : Matrix d) (v : I d → Tensor d) :
    detCup (fun i => pull A (v i)) = A.det ^ d.d * detCup v := by
  unfold detCup
  simp_rw [tensorEntry_expand, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro β _
  rw [← mul_assoc, ← coeff_pull, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro α _
  exact (mul_assoc _ _ _).symm

end HTOrbit.B
