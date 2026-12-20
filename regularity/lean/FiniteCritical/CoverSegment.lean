import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open Set Metric MeasureTheory
open scoped ENNReal

namespace Critical.Cover

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (ν : Measure E) [ν.IsAddHaarMeasure]

/-- A nonnegative function integrated over one end of a family of segments.
The other endpoint is fixed. For t ≥ 1/2 the Jacobian loss is at most 2^n. -/
theorem segment_half {g : E → ℝ} (hg : Continuous g) (hn : ∀ x, 0 ≤ g x)
    {c y : E} {R t : ℝ} (hy : y ∈ ball c R) (ht : t ∈ Icc (1/2 : ℝ) 1) :
    (∫ z in ball c R, g (y + t • (z-y)) ∂ν) ≤
      2 ^ Module.finrank ℝ E * ∫ z in ball c R, g z ∂ν := by
  let B := ball c R
  let u := B.indicator g
  let b := y - t • y
  let v := fun x => u (x+b)
  have hB : MeasurableSet B := isOpen_ball.measurableSet
  have hgB : IntegrableOn g B ν :=
    (hg.continuousOn.integrableOn_compact (isCompact_closedBall c R)).mono_set
      ball_subset_closedBall
  have hu : Integrable u ν := (integrable_indicator_iff hB).mpr hgB
  have hv : Integrable v ν :=
    (measurePreserving_add_right ν b).integrable_comp_of_integrable hu
  have ht0 : 0 < t := by linarith [ht.1]
  have hnonneg : 0 ≤ᵐ[ν] (fun z => v (t • z)) :=
    Filter.Eventually.of_forall (fun z =>
      Set.indicator_nonneg (fun x _ => hn x) (t • z + b))
  have htn : t⁻¹ ≤ 2 := (inv_le_iff_one_le_mul₀ ht0).mpr (by linarith [ht.1])
  calc
    (∫ z in ball c R, g (y + t • (z-y)) ∂ν) = ∫ z in B, v (t • z) ∂ν := by
      apply setIntegral_congr_fun hB
      intro z hz
      have e : t • z + b = y + t • (z-y) := by
        unfold b
        rw [smul_sub]
        abel
      have hm := (convex_ball c R).add_smul_sub_mem hy hz (show t ∈ Icc (0:ℝ) 1 from
        ⟨ht0.le,ht.2⟩)
      change g (y+t • (z-y)) = (ball c R).indicator g (t • z + b)
      rw [e, Set.indicator_of_mem hm]
    _ ≤ ∫ z, v (t • z) ∂ν := setIntegral_le_integral (hv.comp_smul ht0.ne') hnonneg
    _ = (t⁻¹) ^ Module.finrank ℝ E * ∫ z in B, g z ∂ν := by
      rw [Measure.integral_comp_smul_of_nonneg ν v t (hR := ht0.le), smul_eq_mul, inv_pow]
      unfold v
      rw [integral_add_right_eq_self]
      unfold u
      rw [integral_indicator hB]
    _ ≤ 2 ^ Module.finrank ℝ E * ∫ z in ball c R, g z ∂ν :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (inv_nonneg.mpr ht0.le) htn _)
        (setIntegral_nonneg hB (fun x _ => hn x))

/-- Integrability of a continuous kernel on a product of two bounded balls. -/
theorem square_integrable {g : E × E → ℝ} (hg : Continuous g) (c : E) (R : ℝ) :
    Integrable g ((ν.restrict (ball c R)).prod (ν.restrict (ball c R))) := by
  rw [Measure.prod_restrict]
  have hk := isCompact_closedBall c R
  exact (hg.continuousOn.integrableOn_compact (hk.prod hk)).mono_set
    (Set.prod_mono ball_subset_closedBall ball_subset_closedBall)

/-- On the earlier half of the segment integrate first in the other endpoint. -/
theorem segment_slice {g : E → ℝ} (hg : Continuous g) (hn : ∀ x, 0 ≤ g x)
    (c : E) (R : ℝ) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    (∫ y in ball c R, ∫ z in ball c R, g (y + t • (z-y)) ∂ν ∂ν) ≤
      ν.real (ball c R) * (2 ^ Module.finrank ℝ E * ∫ z in ball c R, g z ∂ν) := by
  let B := ball c R
  let H := fun y z => g (y + t • (z-y))
  have hH : Continuous (Function.uncurry H) := by unfold H Function.uncurry; fun_prop
  have hI := square_integrable ν hH c R
  let C := 2 ^ Module.finrank ℝ E * ∫ z in B, g z ∂ν
  have hconst : IntegrableOn (fun _ : E => C) B ν := integrableOn_const measure_ball_lt_top.ne
  change (∫ y in B, ∫ z in B, H y z ∂ν ∂ν) ≤ ν.real B * C
  rw [← smul_eq_mul, ← setIntegral_const]
  rcases le_total (1/2 : ℝ) t with hlate|hearly
  · apply setIntegral_mono_on hI.integral_prod_left hconst isOpen_ball.measurableSet
    exact fun y hy => segment_half ν hg hn hy ⟨hlate,ht.2⟩
  · rw [integral_integral_swap hI]
    apply setIntegral_mono_on hI.integral_prod_right hconst isOpen_ball.measurableSet
    intro z hz
    have he : (fun y => H y z) = fun y => g (z + (1-t) • (y-z)) := by
      funext y
      unfold H
      congr 1
      rw [sub_smul, one_smul, smul_sub, smul_sub]
      abel
    change (∫ y in ball c R, H y z ∂ν) ≤ C
    rw [he]
    exact segment_half ν hg hn hz ⟨by linarith, by linarith [ht.1]⟩


/-- Integral of g along the segment from y to z. -/
noncomputable def segmentMean (g : E → ℝ) (y z : E) : ℝ :=
  ∫ t in Ioc (0:ℝ) 1, g (y + t • (z-y))

theorem segmentMean_integrable {g : E → ℝ} (hg : Continuous g)
    (c y : E) (R : ℝ) :
    IntegrableOn (segmentMean g y) (ball c R) ν := by
  let F := fun z (t : ℝ) => g (y + t • (z-y))
  have hF : Continuous (Function.uncurry F) := by unfold F Function.uncurry; fun_prop
  have hi : Integrable (Function.uncurry F)
      ((ν.restrict (ball c R)).prod (volume.restrict (Ioc (0:ℝ) 1))) := by
    rw [Measure.prod_restrict]
    exact (hF.continuousOn.integrableOn_compact
      ((isCompact_closedBall c R).prod isCompact_Icc)).mono_set
      (Set.prod_mono ball_subset_closedBall Ioc_subset_Icc_self)
  exact hi.integral_prod_left

/-- Use both orders of Fubini on the product of two balls and the parameter
interval. This also proves integrability of the first endpoint average. -/
theorem segmentMean_average {g : E → ℝ} (hg : Continuous g) (hn : ∀ x, 0 ≤ g x)
    (c : E) (R : ℝ) :
    IntegrableOn (fun y => ∫ z in ball c R, segmentMean g y z ∂ν) (ball c R) ν ∧
    (∫ y in ball c R, ∫ z in ball c R, segmentMean g y z ∂ν ∂ν) ≤
      ν.real (ball c R) * (2 ^ Module.finrank ℝ E * ∫ z in ball c R, g z ∂ν) := by
  let C := ν.real (ball c R) * (2 ^ Module.finrank ℝ E * ∫ z in ball c R, g z ∂ν)
  let F := fun (p : E × E) (t : ℝ) => g (p.1 + t • (p.2-p.1))
  have hF : Continuous (Function.uncurry F) := by unfold F Function.uncurry; fun_prop
  let μ := ν.restrict (ball c R)
  have hi : Integrable (Function.uncurry F)
      ((μ.prod μ).prod (volume.restrict (Ioc (0:ℝ) 1))) := by
    unfold μ
    rw [Measure.prod_restrict, Measure.prod_restrict]
    have hk := isCompact_closedBall c R
    exact (hF.continuousOn.integrableOn_compact ((hk.prod hk).prod isCompact_Icc)).mono_set
      (Set.prod_mono (Set.prod_mono ball_subset_closedBall ball_subset_closedBall)
        Ioc_subset_Icc_self)
  have hconst : IntegrableOn (fun _ : ℝ => C) (Ioc (0:ℝ) 1) volume :=
    integrableOn_const (by simp [Real.volume_Ioc])
  have h : Integrable (Function.uncurry (segmentMean g)) (μ.prod μ) := hi.integral_prod_left
  refine ⟨h.integral_prod_left,?_⟩
  calc
    _ = ∫ p, Function.uncurry (segmentMean g) p ∂(μ.prod μ) := (integral_prod _ h).symm
    _ = ∫ t in Ioc (0:ℝ) 1, ∫ p, F p t ∂(μ.prod μ) := integral_integral_swap hi
    _ ≤ ∫ _ in Ioc (0:ℝ) 1, C := by
      apply setIntegral_mono_on hi.integral_prod_right hconst measurableSet_Ioc
      intro t ht
      have e := square_integrable ν (show Continuous (fun p => F p t) from
        by unfold F; fun_prop) c R
      change (∫ p, F p t ∂(μ.prod μ)) ≤ C
      rw [integral_prod _ e]
      exact segment_slice ν hg hn c R (Ioc_subset_Icc_self ht)
    _ = _ := by rw [setIntegral_const, Real.volume_real_Ioc, sub_zero,
      max_eq_left zero_le_one, one_smul]


/-- Choose one original Taylor center by averaging over all starting points.
The center may depend on g and on the ball. -/
theorem exists_segment_center {g : E → ℝ} (hg : Continuous g) (hn : ∀ x, 0 ≤ g x)
    (c : E) {R : ℝ} (hR : 0 < R) :
    ∃ y ∈ ball c R, (∫ z in ball c R, segmentMean g y z ∂ν) ≤
        2 ^ Module.finrank ℝ E * ∫ z in ball c R, g z ∂ν := by
  let B := ball c R
  let U := fun y => ∫ z in B, segmentMean g y z ∂ν
  let C := 2 ^ Module.finrank ℝ E * ∫ z in B, g z ∂ν
  have hB : MeasurableSet B := isOpen_ball.measurableSet
  obtain ⟨hint, hav⟩ := segmentMean_average ν hg hn c R
  by_contra h
  have hp (y : E) (hy : y ∈ B) : 0 < U y - C :=
    sub_pos.mpr (lt_of_not_ge (fun e => h ⟨y,hy,e⟩))
  have hnn : 0 ≤ᵐ[ν.restrict B] (fun y => U y - C) := by
    filter_upwards [ae_restrict_mem hB] with y hy
    exact (hp y hy).le
  have hc : IntegrableOn (fun _ : E => C) B ν := integrableOn_const measure_ball_lt_top.ne
  have hU : IntegrableOn U B ν := hint
  have hs : B ⊆ Function.support (fun y => U y - C) ∩ B :=
    fun y hy => ⟨(hp y hy).ne',hy⟩
  have e := (setIntegral_pos_iff_support_of_nonneg_ae hnn (hU.sub hc)).mpr
    ((measure_ball_pos ν c hR).trans_le (measure_mono hs))
  rw [integral_sub hU hc, setIntegral_const, smul_eq_mul] at e
  exact (sub_pos.mp e).not_ge hav

end Critical.Cover
