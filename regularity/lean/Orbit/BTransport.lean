import Orbit.BTensor
import Orbit.BTelescope
import Orbit.BCupDefs

/-! # Contraction against coordinate powers and invariance under the lifted action -/
noncomputable section
namespace HTOrbit.B
variable {d : Shape}

theorem transport_sub (A : Matrix d) (u v : Tensor d) :
    transport A (u-v) = transport A u - transport A v := by
  funext i
  simp only [transport, pull, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, mul_sub,
    Finset.sum_sub_distrib]

private theorem cancel_det (d : Shape) {r : ℝ} (hr : 0 < r) :
    height d r ^ d.n * r ^ d.d = 1 := by
  have hn : (d.n : ℝ) ≠ 0 := by exact_mod_cast d.hn.ne'
  rw [height, ← Real.rpow_mul_natCast hr.le, exponent, neg_mul,
    div_mul_cancel₀ _ hn, Real.rpow_neg hr.le, Real.rpow_natCast,
    inv_mul_cancel₀ (pow_ne_zero _ hr.ne')]

theorem detCup_transport (A : Matrix d) (ha : 0 < A.det) (v : I d → Tensor d) :
    detCup (fun i => transport A (v i)) = detCup v := by
  unfold transport
  rw [detCup_smul,detCup_pull,← mul_assoc,cancel_det d ha,one_mul]


theorem detCup_axis (d : Shape) : detCup (d:=d) axis = 1 := by
  let q : I d → Ind d := fun i _ => i
  rw [detCup,Finset.sum_eq_single_of_mem q (Finset.mem_univ _)]
  · have hq : coeff (d := d) q = 1 := by
      refine Finset.prod_eq_one fun _ _ => ?_
      exact eps_id d
    rw [hq,one_mul]
    simp [axis,power,q,basis]
  · intro α _ hne
    have h : ∃ i j, α i j ≠ i := by
      by_contra! he
      exact hne (funext fun i => funext fun j => he i j)
    obtain ⟨i,j,hij⟩ := h
    rw [Finset.prod_eq_zero (Finset.mem_univ i),mul_zero]
    unfold axis power
    rw [Finset.prod_eq_zero (Finset.mem_univ j)]
    simp [basis,hij]

end HTOrbit.B
