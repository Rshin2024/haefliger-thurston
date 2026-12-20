import FiniteCritical.CoverMax
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.WithDensity
/-! A continuous nonnegative density and its maximal superlevel set.
The density is a real function while the measure comparison uses extended
reals, in particular the bad set is proved to have finite measure.
-/

namespace Critical.Cover

open Metric Set MeasureTheory
open scoped ContDiff ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (ν : Measure E) [ν.IsAddHaarMeasure] {g : E → ℝ} {T : ℝ}

/-- Uncentered maximal superlevel set for the density g. -/
def bad (g : E → ℝ) (T : ℝ) : Set E :=
  level ν (ν.withDensity (fun x => ENNReal.ofReal (g x))) T

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [ν.IsAddHaarMeasure] in
theorem isOpen_bad (g : E → ℝ) (T : ℝ) : IsOpen (bad ν g T) :=
  isOpen_level ν _ _

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
    [ν.IsAddHaarMeasure] in
theorem density_real (hg : Integrable g ν) (hn : ∀ x, 0 ≤ g x)
    {s : Set E} (hs : MeasurableSet s) :
    (ν.withDensity (fun x => ENNReal.ofReal (g x))).real s = ∫ x in s, g x ∂ν := by
  rw [measureReal_def, withDensity_apply _ hs]
  exact (integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hn)
    (hg.integrableOn.aestronglyMeasurable)).symm

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ν.IsAddHaarMeasure] in
theorem integral_le_of_exterior (hg : Integrable g ν) (hn : ∀ x, 0 ≤ g x)
    {c : E} {R : ℝ} (hR : 0 < R)
    (hout : ∃ y ∈ ball c R, y ∉ bad ν g T) :
    (∫ z in ball c R, g z ∂ν) ≤ T * ν.real (ball c R) := by
  obtain ⟨y,hy,he⟩ := hout
  rw [← density_real ν hg hn isOpen_ball.measurableSet]
  exact not_lt.mp fun h => he ⟨c,R,hR,hy,h⟩

theorem value_le_of_exterior (hc : Continuous g) (hg : Integrable g ν) (hn : ∀ x, 0 ≤ g x)
    {x : E} (hx : x ∉ bad ν g T) : g x ≤ T := by
  by_contra! h
  let b := (g x+T)/2
  have hb : T < b := by unfold b; linarith
  have hb' : 0 < g x - b := by unfold b; linarith
  obtain ⟨s,hs,hclose⟩ := Metric.continuous_iff.mp hc x _ hb'
  have hlo (y : E) (hy : y ∈ ball x s) : b ≤ g y := by
    have hdist := hclose y (mem_ball.mp hy)
    rw [Real.dist_eq, abs_lt] at hdist
    linarith [hdist.1]
  have hu := integral_le_of_exterior ν hg hn hs ⟨x,mem_ball_self hs,hx⟩
  have hcst : IntegrableOn (fun _ => b) (ball x s) ν :=
    integrableOn_const measure_ball_lt_top.ne
  have hle := setIntegral_mono_on hcst hg.integrableOn isOpen_ball.measurableSet hlo
  rw [setIntegral_const, smul_eq_mul, mul_comm (ν.real _)] at hle
  exact (mul_lt_mul_of_pos_right hb (ball_real_pos ν x hs)).not_ge (hle.trans hu)

theorem bad_volume (hg : Integrable g ν) (hn : ∀ x, 0 ≤ g x) (hT : 0 < T) :
    ν (bad ν g T) ≤ ENNReal.ofReal (3 ^ Module.finrank ℝ E * (∫ x, g x ∂ν) / T) := by
  let μ := ν.withDensity (fun x => ENNReal.ofReal (g x))
  have : IsFiniteMeasure μ := by
    constructor
    unfold μ
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact hg.lintegral_lt_top
  have h := maximal_weak ν μ hT
  unfold μ at h
  rwa [density_real ν hg hn MeasurableSet.univ, setIntegral_univ] at h


/-- A ball with high average must meet the support and have radius below s
once the total mass is at most T times the volume of an s-ball. -/
theorem bad_support (hg : Integrable g ν) (hn : ∀ x, 0 ≤ g x)
    (hT : 0 < T) {c : E} {b s : ℝ}
    (ho : ∀ x ∉ closedBall c b, g x = 0)
    (hm : (∫ x, g x ∂ν) ≤ T * ν.real (ball 0 s)) :
    bad ν g T ⊆ closedBall c (b + 2*s) := by
  rintro x ⟨p,r,hr,hx,hh⟩
  rw [density_real ν hg hn isOpen_ball.measurableSet] at hh
  have hsmall : r < s := by
    by_contra! e
    have hvol : ν.real (ball 0 s) ≤ ν.real (ball p r) := by
      rw [← Measure.addHaar_real_ball_center ν p s]
      exact measureReal_mono (ball_subset_ball e) measure_ball_lt_top.ne
    apply hh.not_ge
    exact (setIntegral_le_integral hg (Filter.Eventually.of_forall hn)).trans
      (hm.trans (mul_le_mul_of_nonneg_left hvol hT.le))
  by_contra h
  have zero (y : E) (hy : y ∈ ball p r) : g y = 0 := by
    apply ho
    intro hmem
    have hx' := mem_ball.mp hx
    have hy' := mem_ball.mp hy
    rw [dist_comm y p] at hy'
    apply h
    rw [mem_closedBall]
    linarith [mem_closedBall.mp hmem,dist_triangle x p y,dist_triangle x y c]
  rw [setIntegral_eq_zero_of_forall_eq_zero zero] at hh
  exact (mul_nonneg hT.le measureReal_nonneg).not_gt hh

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Elementary L² to L¹ conversion adapted to the factor 4 in the squared
jet estimate. The auxiliary scale d is positive and is not a lower bound. -/
theorem supported_l1 {K : Set E} (hK : IsCompact K) (hc : Continuous g)
    (ho : ∀ x ∉ K, g x = 0) {d : ℝ} (hd : 0 < d)
    (hsmall : (∫ x, g x ^ 2 ∂ν) ≤ 4*d^2) :
    (∫ x, g x ∂ν) ≤ (4 + ν.real K) * d := by
  have hi : IntegrableOn g K ν := hc.continuousOn.integrableOn_compact hK
  have hi2 : IntegrableOn (fun x => g x ^ 2) K ν :=
    (hc.pow 2).continuousOn.integrableOn_compact hK
  have hic : IntegrableOn (fun _ => d^2) K ν := integrableOn_const hK.measure_lt_top.ne
  have hb : (∫ x in K, d * g x ∂ν) ≤ ∫ x in K, (g x)^2 + d^2 ∂ν := by
    apply setIntegral_mono_on (hi.const_mul d) (hi2.add hic) hK.measurableSet
    intro x _
    change d * g x ≤ (g x)^2 + d^2
    nlinarith [sq_nonneg (g x - d),sq_nonneg (g x),sq_nonneg d]
  have ho2 (x : E) (hx : x ∉ K) : (g x)^2 = 0 := by simp [ho x hx]
  rw [integral_const_mul, setIntegral_eq_integral_of_forall_compl_eq_zero ho,
    integral_add hi2 hic, setIntegral_eq_integral_of_forall_compl_eq_zero ho2,
    setIntegral_const, smul_eq_mul] at hb
  apply le_of_mul_le_mul_left _ hd
  exact hb.trans ((add_le_add_left hsmall _).trans_eq (by ring))

end Critical.Cover
