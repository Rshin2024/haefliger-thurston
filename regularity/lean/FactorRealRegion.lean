import FactorSupChain

/-!
# Uniform domains and the actual transport displacement

Subtract the inverse global affine map from each auxiliary transport.
The difference is supported on a fixed closed ball, independently of
the input and scale, and has all the same derivatives of order ≥ 2.
-/

noncomputable section
namespace HaefligerThurston.Factor.Geometry
open MeasureTheory Set Metric Coordinates Partitions
open scoped ContDiff

namespace Atlas

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] (a : Atlas X)

def reach := 5 + ∑ i, ‖a.p i‖
def domain := closedBall (0:X) a.reach
def outerDomain := closedBall (0:X) (3*a.reach)
def speed := 1 + rate (2*a.m+1)
def volumeCost := (2:ℝ) ^ Module.finrank ℝ X *
  (1 + rate ((2*a.m+1)*Module.finrank ℝ X))

lemma reach_ge : 5 ≤ a.reach :=
  le_add_of_nonneg_right (Finset.sum_nonneg (fun _ _ => norm_nonneg _))

lemma center_le (i : Fin a.m) : ‖a.p i‖ ≤ a.reach - 5 := by
  rw [reach,add_sub_cancel_left]
  exact Finset.single_le_sum (f := fun j => ‖a.p j‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)

lemma speed_ge : 1 ≤ a.speed := le_add_of_nonneg_right (rate_nn _)
lemma volumeCost_ge : 1 ≤ a.volumeCost :=
  one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
    (le_add_of_nonneg_right (rate_nn _))

lemma domain_compact [FiniteDimensional ℝ X] : IsCompact a.domain := isCompact_closedBall .. 
lemma outerDomain_compact [FiniteDimensional ℝ X] : IsCompact a.outerDomain := isCompact_closedBall ..

end Atlas

namespace Data

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  {a : Atlas X} {δ η ε : ℝ} {g : X → X} (b : Data a δ η ε g)

def linInv (i : Fin a.m) := (affine b.δpos.le (a.p i)).symm
def offset (i : Fin a.m) : X → X := ⇑(b.T i) - ⇑(b.linInv i)

lemma linInv_smooth (i : Fin a.m) : ContDiff ℝ ∞ (⇑(b.linInv i)) :=
  (contDiff_id.add contDiff_const).const_smul (1+δ)⁻¹

lemma offset_smooth (i : Fin a.m) : ContDiff ℝ ∞ (b.offset i) :=
  (b.T_smooth i).1.sub (b.linInv_smooth i)

lemma linInv_top (i : Fin a.m) {r : ℕ} (hr : 2 ≤ r) (x : X) :
    iteratedFDeriv ℝ r (b.linInv i) x = 0 := by
  let c := (4*δ) • a.p i
  have h : ContDiff ℝ ∞ (fun _ : X => c) := contDiff_const
  have he : ⇑(b.linInv i) = (1+δ)⁻¹ • (id + fun _ : X => c) := rfl
  have hh : ContDiff ℝ ∞ (id + fun _ : X => c) := contDiff_id.add h
  ext v
  rw [he,scale_top _ hh,add_top contDiff_id h,id_zero hr,
    iteratedFDeriv_const_of_ne (by omega : r ≠ 0),Pi.zero_apply,zero_apply,add_zero,smul_zero]

lemma offset_top (i : Fin a.m) (d : ℕ) (hd : 2 ≤ d) (x : X) :
    iteratedFDeriv ℝ d (b.T i) x = iteratedFDeriv ℝ d (b.offset i) x := by
  rw [offset,iteratedFDeriv_sub_apply ((b.T_smooth i).1.contDiffAt.of_le (by simp))
    ((b.linInv_smooth i).contDiffAt.of_le (by simp)),b.linInv_top i hd x,sub_zero]

lemma inv_growth (i : Fin a.m) (x : X) :
    ‖x‖ ≤ 2*‖b.linInv i x‖ + (a.reach - 5) := by
  have hx : expand δ (a.p i) (b.linInv i x) = x :=
    (affine b.δpos.le (a.p i)).apply_symm_apply _
  have hd := b.δpos
  calc
    _ = ‖expand δ (a.p i) (b.linInv i x)‖ := congrArg norm hx.symm
    _ ≤ _ := by
      rw [expand]
      apply (norm_sub_le ..).trans
      rw [norm_smul,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ 1+δ),
        Real.norm_of_nonneg (by positivity : 0 ≤ 4*δ)]
      exact add_le_add (mul_le_mul_of_nonneg_right (by linarith [b.δsmall]) (norm_nonneg _))
        ((mul_le_of_le_one_left (norm_nonneg _) (by linarith [b.δsmall])).trans (a.center_le i))

include b in
lemma g_radius_two (x : X) (hx : 2 < ‖x‖) : g x = 0 :=
  b.support x (by linarith [b.δsmall])

include b in
lemma g_domain (x : X) (hx : x ∉ a.domain) : g x = 0 := by
  rw [Atlas.domain,mem_closedBall_zero_iff] at hx
  exact b.g_radius_two x (by linarith [a.reach_ge])

lemma outside_affine (i : Fin a.m) (x : X) (hx : x ∉ a.domain) :
    b.T i x = b.linInv i x := by
  rw [Atlas.domain,mem_closedBall_zero_iff] at hx
  have hz : 2 < ‖b.linInv i x‖ := by linarith [b.inv_growth i x]
  apply (b.Q i.castSucc).injective
  rw [(b.transport i x).1,b.product_support _ x (by linarith [b.δpos,a.reach_ge]),
    b.value,b.g_radius_two _ hz,smul_zero,add_zero]
  rfl

lemma offset_vanishes (i : Fin a.m) (x : X) (hx : x ∉ a.domain) : b.offset i x = 0 :=
  sub_eq_zero.mpr (b.outside_affine i x hx)

lemma outer_domain (i : Fin a.m) (x : X) (hx : x ∉ a.outerDomain) : b.T i x ∉ a.domain := by
  rw [Atlas.outerDomain,mem_closedBall_zero_iff] at hx
  have hx' : x ∉ a.domain := by
    rw [Atlas.domain,mem_closedBall_zero_iff]
    linarith [a.reach_ge]
  rw [b.outside_affine i _ hx',Atlas.domain,mem_closedBall_zero_iff]
  linarith [b.inv_growth i x]

lemma uniform_speed (i : Fin a.m) (x : X) : ‖fderiv ℝ (b.T i) x‖ ≤ a.speed := by
  have hd := b.δpos
  have he := b.εpos
  have hn := rate_nn (2*a.m+1)
  apply (b.derivative_bound i x).trans
  exact (div_le_self (by positivity) (le_add_of_nonneg_right hd.le)).trans
    (add_le_add le_rfl (mul_le_of_le_one_right hn (by linarith [b.εsmall])))

variable [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [μ.IsAddHaarMeasure]

include μ in
lemma uniform_jacobian (i : Fin a.m) (x : X) :
    |(fderiv ℝ (b.T i).symm x).det| ≤ a.volumeCost := by
  have hd := b.δpos
  have he := b.εpos
  have hn := rate_nn ((2*a.m+1)*Module.finrank ℝ X)
  apply (b.jacobian_bound μ i x).trans
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith [b.δsmall]) _)
    (add_le_add le_rfl (mul_le_of_le_one_right hn (by linarith [b.εsmall])))
    (by positivity) (by positivity)

end Data
end HaefligerThurston.Factor.Geometry
