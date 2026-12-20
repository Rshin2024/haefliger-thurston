import Orbit.BBase
import Peak.ATelescope

/-! The cup differential cancels separately in every coordinate of the determinant sum. -/
namespace HTOrbit.B

variable {d : Shape}

theorem detCup_zero (v : I d → Tensor d) {i : I d} (h : v i = 0) :
    detCup v = 0 := by
  unfold detCup
  refine Finset.sum_eq_zero fun α _ => ?_
  rw [Finset.prod_eq_zero (Finset.mem_univ i), mul_zero]
  rw [h]
  rfl

theorem detCup_smul (r : ℝ) (v : I d → Tensor d) :
    detCup (fun i => r • v i) = r^d.n * detCup v := by
  unfold detCup
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [mul_left_comm]

theorem cup_telescope (l r : I d → Tensor d) :
    (∑ j : Fin (d.p+2), (-1 : ℝ)^j.val * detCup (fun i : I d =>
      if j.val ≤ i.val then r i else if j.val = i.val+1 then l i + r i else l i)) = 0 := by
  simp only [detCup, Finset.mul_sum, ite_apply, Pi.add_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun α _ => ?_
  calc
    _ = coeff α * (∑ j : Fin (d.p+2), (-1 : ℝ)^j.val * ∏ i : I d,
        if j.val ≤ i.val then r i (α i)
        else if j.val = i.val+1 then l i (α i) + r i (α i) else l i (α i)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
    _ = 0 := by
      rw [Peak.A.cup_telescope (n := d.n) (fun i => l i (α i)) (fun i => r i (α i)), mul_zero]

end HTOrbit.B
