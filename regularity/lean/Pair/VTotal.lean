import Pair.VLaws
import Pair.VLinear
import Pair.VHigh
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Linear relations and a diagonal lower bound for fiber averages -/
noncomputable section
namespace HTPair.V
open HTOrbit.V MeasureTheory
open scoped ENNReal

variable {G J Y Z : Type} [Group G] [Countable G] [Countable J]
    [MeasurableSpace Y] [MeasurableSpace Z] {ν : Measure Y} {σ : Measure Z}
    [IsProbabilityMeasure σ]
    {s : Space G} {K : J → s.X → G → ℝ} {E : J → Set s.X}
    (f : Fiber s ν σ) (h : Rows s K) (b : Trunc s K Set.univ E)

private theorem diag_integrable (y : Y) (m : ℕ) : Integrable (diag f b y m) σ := by
  refine (integrable_const (1 : ℝ)).mono' (diag_meas f b y m).aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun z => by
    rw [Real.norm_eq_abs, abs_of_nonneg (diag_nonneg f b y m z)]
    exact diag_le_one f b y m z

/-- Removing a set of mass at most one quarter and losing at most another
quarter on the diagonal leaves at least half of the initial column. -/
theorem half_le_diag_integral (y : Y) (D : Set Z) (hsize : 3/4 ≤ σ.real D) (m : ℕ)
    (hdiag : (∫⁻ z, b.loss m (f.point (y,z)) ∂σ) ≤ ENNReal.ofReal (1/4)) :
    1/2 ≤ ∫ z in D, diag f b y m z ∂σ := by
  have hlin : (∫⁻ z in D, ENNReal.ofReal (1 - diag f b y m z) ∂σ) ≤
      ENNReal.ofReal (1/4) :=
    (lintegral_mono' Measure.restrict_le_self le_rfl).trans hdiag
  have hl : (∫ z in D, 1 - diag f b y m z ∂σ) ≤ 1/4 := by
    rw [integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun z => sub_nonneg.mpr (diag_le_one f b y m z))
      (measurable_const.sub (diag_meas f b y m)).aestronglyMeasurable]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hlin).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  rw [integral_sub (integrable_const (1 : ℝ)) (diag_integrable f b y m).integrableOn,
    setIntegral_const, smul_eq_mul, mul_one] at hl
  linarith

/-- Integrating against the same column and over the same domain preserves
all pointwise linear identities, including the one-sided identity test. -/
theorem total_linear_of_integrable (y : Y) (D : Set Z) (C : Set (Y × Z))
    (hD : MeasurableSet D) (hsize : 3/4 ≤ σ.real D)
    (hC : ∀ z ∈ D, (y,z) ∈ C) (m : ℕ)
    (hdiag : (∫⁻ z, b.loss m (f.point (y,z)) ∂σ) ≤ ENNReal.ofReal (1/4))
    (hInt : ∀ j u, IntegrableOn (eval f h b y m j u) D σ) :
    Linear f K C y (total f h b y D m) where
  zero j u hz := by
    unfold total
    calc
      _ = ∫ _ in D, (0 : ℝ) ∂σ := setIntegral_congr_fun hD fun z hZ =>
        eval_zero f h b y m j u z (hz z (hC z hZ))
      _ = 0 := integral_zero _ _
  eq j u k v he := by
    exact setIntegral_congr_fun hD fun z hZ =>
      eval_eq f h b y m j u k v z (he z (hC z hZ))
  add j u k v l a ha := by
    unfold total
    rw [← integral_add (hInt k v) (hInt l a)]
    exact setIntegral_congr_fun hD fun z hZ =>
      eval_add f h b y m j u k v l a z (ha z (hC z hZ))
  hit j c hc ht ho := by
    unfold total
    calc
      c/2 = c * (1/2) := by ring
      _ ≤ c * ∫ z in D, diag f b y m z ∂σ :=
        mul_le_mul_of_nonneg_left (half_le_diag_integral f b y D hsize m hdiag) hc.le
      _ = ∫ z in D, c * diag f b y m z ∂σ := (integral_const_mul _ _).symm
      _ ≤ _ := by
        refine setIntegral_mono_on ((diag_integrable f b y m).const_mul c).integrableOn
          (hInt j 1) hD ?_
        intro z hZ
        have h₁ : f.tie y 1 1 :=
          (f.same y z 1 1).mp ((s.tie_equiv (f.point (y,z))).refl 1)
        rw [eval_hit f h b y m j z (ho z (hC z hZ))]
        exact mul_le_mul_of_nonneg_right (ht z (hC z hZ) 1 h₁) (diag_nonneg f b y m z)

theorem total_linear (y : Y) (D : Set Z) (C : Set (Y × Z))
    (hD : MeasurableSet D) (hsize : 3/4 ≤ σ.real D) (hd : RowBound f h y D)
    (hC : ∀ z ∈ D, (y,z) ∈ C) (m : ℕ)
    (hdiag : (∫⁻ z, b.loss m (f.point (y,z)) ∂σ) ≤ ENNReal.ofReal (1/4)) :
    Linear f K C y (total f h b y D m) :=
  total_linear_of_integrable f h b y D C hD hsize hC m hdiag
    (eval_integrable f h b y D hD hd m)

end HTPair.V
