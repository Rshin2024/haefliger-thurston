import FiniteCritical.CoverSymm
import FiniteCritical.CoverTaylor

/-! Pointwise and integrated Taylor control from the oscillation of the top jet. -/

namespace Critical.Cover
open Metric Set MeasureTheory
open scoped ContDiff ENNReal

universe u
variable {X Y : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {r : ℕ} {f : X → Y}

omit [CompleteSpace Y] in
theorem higher_zero {g : X → Y} (hg : ∀ x, iteratedFDeriv ℝ r g x = 0) (x : X) :
    iteratedFDeriv ℝ (r+1) g x = 0 := by
  have h : iteratedFDeriv ℝ r g = 0 := funext hg
  rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, h]
  simp
  ext
  rfl

omit [CompleteSpace Y] in
theorem constant_top {g : X → Y} (hg : ContDiff ℝ ∞ g)
    (he : ∀ x, iteratedFDeriv ℝ (r+1) g x = 0) (x y : X) :
    iteratedFDeriv ℝ r g x = iteratedFDeriv ℝ r g y := by
  apply is_const_of_fderiv_eq_zero
    (hg.differentiable_iteratedFDeriv (m := r) (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top r)))
  intro z
  have h := he z
  rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply] at h
  exact (map_eq_zero_iff _ (LinearIsometryEquiv.injective _)).mp h

/-- Taylor's bound with all lower jets zero at the base point. -/
theorem remainder_of_vanishing {x z : X} {R η : ℝ} (hr : 0 < r)
    (hf : ContDiff ℝ r f) (hz : z ∈ ball x R)
    (hlo : ∀ j < r, iteratedFDeriv ℝ j f x = 0)
    (hhi : ∀ w ∈ ball x R, ‖iteratedFDeriv ℝ r f w‖ ≤ η) :
    ‖f z‖ ≤ R^r * η := by
  have hR : 0 < R := dist_nonneg.trans_lt (mem_ball.mp hz)
  have hx := mem_ball_self (x := x) hR
  have hpol : polynomial f r x z = 0 := by
    unfold polynomial
    apply Finset.sum_eq_zero
    intro k hk
    rw [hlo k (Finset.mem_range.mp hk), zero_apply, smul_zero]
  have h := polynomial_remainder_le hr hf x z
  rw [hpol, sub_zero] at h
  refine h.trans (mul_le_mul ?_ ?_ ?_ (by positivity))
  · exact pow_le_pow_left₀ (norm_nonneg _) ((dist_eq_norm z x).symm.le.trans
      (mem_ball.mp hz).le) r
  · have hi : Continuous (fun t : ℝ => ‖iteratedFDeriv ℝ r f (x + t • (z-x))‖) :=
      (hf.continuous_iteratedFDeriv'.comp
        (continuous_const.add (continuous_id.smul continuous_const))).norm
    have he : IntegrableOn (fun _ => η) (Ioc (0:ℝ) 1) volume :=
      integrableOn_const (by simp [Real.volume_Ioc])
    have hu := setIntegral_mono_on
      ((hi.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self)
      he measurableSet_Ioc (fun t ht => hhi _ ((convex_ball x R).add_smul_sub_mem hx hz
        (Ioc_subset_Icc_self ht)))
    rwa [setIntegral_const, Real.volume_real_Ioc, sub_zero, max_eq_left zero_le_one,
      one_smul] at hu
  · exact setIntegral_nonneg measurableSet_Ioc (fun _ _ => norm_nonneg _)

/-- Degree-r Taylor approximation with no (r+1)-st derivative assumption. -/
theorem polynomial_modulus {x z : X} {R η : ℝ} (hr : 0 < r)
    (hf : ContDiff ℝ r f) (hz : z ∈ ball x R)
    (hhi : ∀ w ∈ ball x R,
      ‖iteratedFDeriv ℝ r f w - iteratedFDeriv ℝ r f x‖ ≤ η) :
    ‖f z - polynomial f (r+1) x z‖ ≤ R^r * η := by
  let P := polynomial f (r+1) x
  have hP : ContDiff ℝ ∞ P := polynomial_smooth f _ _
  refine remainder_of_vanishing (f := f-P) hr (hf.sub (hP.of_le (by simp))) hz ?_ ?_
  · intro j hj
    rw [iteratedFDeriv_sub (hf.of_le (by exact_mod_cast hj.le)) (hP.of_le (by simp)),
      Pi.sub_apply, sub_eq_zero]
    exact (polynomial_matches hf x j hj.le).symm
  · intro w hw
    have hmatch : iteratedFDeriv ℝ r P x = iteratedFDeriv ℝ r f x :=
      polynomial_matches hf x r le_rfl
    rw [iteratedFDeriv_sub hf (hP.of_le (by simp)), Pi.sub_apply,
      constant_top hP (polynomial_flat f (r+1) x) w x, hmatch]
    exact hhi w hw

variable [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    (ν : Measure X) [ν.IsAddHaarMeasure]

theorem polynomial_modulus_integral {x : X} {R η : ℝ} (hr : 0 < r)
    (hf : ContDiff ℝ r f)
    (hhi : ∀ w ∈ ball x R,
      ‖iteratedFDeriv ℝ r f w - iteratedFDeriv ℝ r f x‖ ≤ η) :
    (∫ z in ball x R, ‖f z - polynomial f (r+1) x z‖ ∂ν) ≤
      R^r * η * ν.real (ball x R) := by
  have hi : IntegrableOn (fun z => ‖f z - polynomial f (r+1) x z‖) (ball x R) ν :=
    ((hf.continuous.sub (polynomial_smooth f _ x).continuous).norm.continuousOn.integrableOn_compact
      (isCompact_closedBall x R)).mono_set ball_subset_closedBall
  have hc : IntegrableOn (fun _ => R^r * η) (ball x R) ν :=
    integrableOn_const measure_ball_lt_top.ne
  have bound := setIntegral_mono_on hi hc isOpen_ball.measurableSet
    (fun _ hz => polynomial_modulus hr hf hz hhi)
  rwa [setIntegral_const, smul_eq_mul, mul_comm (ν.real _)] at bound

end Critical.Cover
