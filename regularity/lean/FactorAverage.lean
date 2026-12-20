import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity

/-!
# Averaging rays with respect to additive Haar measure

At t > 0, scaling the direction variable costs t to the negative
dimension. The weight from the iterated one-dimensional estimate
compensates it before integration in t.
-/

noncomputable section
namespace HaefligerThurston.Factor.Ray
open MeasureTheory Set Metric

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [μ.IsAddHaarMeasure]

lemma slice (x : X) {m : ℕ} (hm : Module.finrank ℝ X ≤ m) (K : Set X)
    {f : X → ℝ} (hf : Continuous f) (hk : HasCompactSupport f) (hn : ∀ y, 0 ≤ f y)
    (t : ℝ) (ht : t ∈ Ioc (0:ℝ) 1) :
    (∫ v in K, t^m * f (x + t • v) ∂μ) ≤ ∫ y, f y ∂μ := by
  have hp := ht.1
  let T : X ≃ₜ X := (Homeomorph.smul (isUnit_iff_ne_zero.mpr hp.ne').unit).trans
    (Homeomorph.addLeft x)
  have hT : ∀ v, T v = x + t • v := fun _ => rfl
  have hi := (hf.comp T.continuous).integrable_of_hasCompactSupport
    (μ := μ) (hk.comp_homeomorph T)
  have hnn : 0 ≤ᵐ[μ] (f ∘ T) := Filter.Eventually.of_forall fun v => hn (T v)
  have hh := setIntegral_le_integral (s := K) hi hnn
  simp only [Function.comp_apply, hT] at hh
  rw [integral_const_mul]
  apply (mul_le_mul_of_nonneg_left hh (pow_nonneg hp.le _)).trans
  rw [μ.integral_comp_smul_of_nonneg (fun y => f (x+y)) t (hR := hp.le),
    integral_add_left_eq_self f x, smul_eq_mul, ← mul_assoc]
  apply mul_le_of_le_one_left (integral_nonneg hn)
  rw [← div_eq_mul_inv, div_le_one (by positivity : 0 < t ^ Module.finrank ℝ X)]
  exact pow_le_pow_of_le_one hp.le ht.2 hm

lemma average (x : X) {m : ℕ} (hm : Module.finrank ℝ X ≤ m) {K : Set X} (hK : IsCompact K)
    {f : X → ℝ} (hf : Continuous f) (hk : HasCompactSupport f) (hn : ∀ y, 0 ≤ f y)
    {A H : ℝ} (ha : 0 ≤ A)
    (hb : ∀ v ∈ K, H ≤ A * ∫ t in (0:ℝ)..1, t^m * f (x + t • v)) :
    μ.real K * H ≤ A * ∫ y, f y ∂μ := by
  let F := fun (v : X) (t : ℝ) => t^m * f (x + t • v)
  have hfc : Continuous (Function.uncurry F) := by
    unfold F Function.uncurry
    fun_prop
  have hint : Integrable (Function.uncurry F)
      ((μ.restrict K).prod (volume.restrict (Ioc (0:ℝ) 1))) := by
    rw [Measure.prod_restrict]
    exact (hfc.continuousOn.integrableOn_compact (hK.prod isCompact_Icc)).mono_set
      (Set.prod_mono_right Ioc_subset_Icc_self)
  have hl : IntegrableOn (fun v => ∫ t in Ioc (0:ℝ) 1, F v t) K μ :=
    hint.integral_prod_left
  have hr : IntegrableOn (fun t => ∫ v in K, F v t ∂μ) (Ioc (0:ℝ) 1) volume :=
    hint.integral_prod_right
  have h1 : (∫ _ in K, H ∂μ) ≤ ∫ v in K, A * (∫ t in Ioc (0:ℝ) 1, F v t) ∂μ := by
    apply setIntegral_mono_on (integrableOn_const hK.measure_lt_top.ne)
      (hl.const_mul A) hK.measurableSet
    intro v hv
    have h := hb v hv
    rw [intervalIntegral.integral_of_le zero_le_one] at h
    exact h
  have h2 : (∫ t in Ioc (0:ℝ) 1, ∫ v in K, F v t ∂μ) ≤
      ∫ _ in Ioc (0:ℝ) 1, ∫ y, f y ∂μ := by
    apply setIntegral_mono_on hr (integrableOn_const (by simp [Real.volume_Ioc])) measurableSet_Ioc
    exact fun t ht => slice μ x hm K hf hk hn t ht
  rw [setIntegral_const, smul_eq_mul, integral_const_mul, integral_integral_swap hint] at h1
  rw [setIntegral_const, Real.volume_real_Ioc, sub_zero, max_eq_left zero_le_one, one_smul] at h2
  exact h1.trans (mul_le_mul_of_nonneg_left h2 ha)

end HaefligerThurston.Factor.Ray
