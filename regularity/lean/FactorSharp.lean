import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sharp L² bound for a transported partition of unity

There is no dependence on the number of patches multiplying the principal
term. The argument applies as well to inflated weights ρⱼ + ε, absorbing
the matrix error of each transport into a single Cauchy–Schwarz estimate.
-/

noncomputable section
namespace HaefligerThurston.Factor
open MeasureTheory Set

variable {I : Type*} [Fintype I]

theorem weighted_square {w u : I → ℝ} {A L y : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i ≤ A)
    (hy : 0 ≤ y) (h : y ≤ L * ∑ i, w i * u i) :
    y ^ 2 ≤ (L ^ 2 * A) * ∑ i, w i * u i ^ 2 := by
  have hn : ∀ i ∈ Finset.univ, 0 ≤ w i * u i ^ 2 :=
    fun i _ => mul_nonneg (hw i) (sq_nonneg _)
  have hc : (∑ i, w i * u i) ^ 2 ≤ (∑ i, w i) * ∑ i, w i * u i ^ 2 :=
    Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _
      (fun i _ => hw i) hn (fun i _ => le_of_eq (by ring))
  apply (pow_le_pow_left₀ hy h 2).trans
  rw [mul_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hc.trans
    (mul_le_mul_of_nonneg_right hs (Finset.sum_nonneg hn))) (sq_nonneg _)

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [μ.IsAddHaarMeasure]

/-- A genuine change of variables. The bound is on the derivative of
the inverse, matching the direction of the transport. -/
theorem pullback_bound (T : X ≃ₜ X) (T' : X → X →L[ℝ] X)
    (hd : ∀ x, HasFDerivAt T.symm (T' x) x)
    {J : ℝ} (hj : ∀ x, |(T' x).det| ≤ J)
    {v : X → ℝ} (hv : Continuous v) (hk : HasCompactSupport v)
    (hn : ∀ x, 0 ≤ v x) :
    (∫ x, v (T x) ∂μ) ≤ J * ∫ x, v x ∂μ := by
  have hint := hv.integrable_of_hasCompactSupport (μ := μ) hk
  have ht := (hv.comp T.continuous).integrable_of_hasCompactSupport
    (μ := μ) (hk.comp_homeomorph T)
  have hf : ∀ x ∈ (univ : Set X), HasFDerivWithinAt T.symm (T' x) univ x :=
    fun x _ => (hd x).hasFDerivWithinAt
  have he := integral_image_eq_integral_abs_det_fderiv_smul μ MeasurableSet.univ
    hf T.symm.injective.injOn (v ∘ T)
  have hi := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul μ MeasurableSet.univ
    hf T.symm.injective.injOn (v ∘ T)
  simp only [image_univ, T.symm.surjective.range_eq, setIntegral_univ, integrableOn_univ,
    Function.comp_apply, Homeomorph.apply_symm_apply, smul_eq_mul] at he hi
  rw [he, ← integral_const_mul]
  exact integral_mono (hi.mp ht) (hint.const_mul J)
    (fun x => mul_le_mul_of_nonneg_right (hj x) (hn x))

/-- Real-valued L² size. Inputs to the bound below are continuous with
compact support. In the application they are pointwise tensor norms. -/
def size (u : X → ℝ) := Real.sqrt (∫ x, u x ^ 2 ∂μ)

set_option maxHeartbeats 250000 in
theorem sharp_transport (T : I → X ≃ₜ X) (T' : I → X → X →L[ℝ] X)
    (hd : ∀ i x, HasFDerivAt (T i).symm (T' i x) x)
    {J A B L : ℝ} (hj : ∀ i x, |(T' i x).det| ≤ J)
    (hJ : 0 ≤ J) (hA : 0 ≤ A) (hB : 0 ≤ B) (hL : 0 ≤ L)
    (w : I → X → ℝ) (hw : ∀ i, Continuous (w i)) (hw₀ : ∀ i x, 0 ≤ w i x)
    (ha : ∀ x, ∑ i, w i (T i x) ≤ A) (hb : ∀ x, ∑ i, w i x ≤ B)
    {u y : X → ℝ} (hu : Continuous u) (hku : HasCompactSupport u)
    (hy : Continuous y) (hky : HasCompactSupport y) (hy₀ : ∀ x, 0 ≤ y x)
    (hp : ∀ x, y x ≤ L * ∑ i, w i (T i x) * u (T i x)) :
    size μ y ≤ L * Real.sqrt (A * J * B) * size μ u := by
  let v := fun i x => w i x * u x ^ 2
  have hvc : ∀ i, Continuous (v i) := fun i => (hw i).mul (hu.pow 2)
  have hvk : ∀ i, HasCompactSupport (v i) :=
    fun i => HasCompactSupport.mul_left (f := w i) (f' := fun x => u x ^ 2)
      (hku.comp_left (g := fun t : ℝ => t^2) (by norm_num))
  have hvn : ∀ i x, 0 ≤ v i x := fun i x => mul_nonneg (hw₀ i x) (sq_nonneg _)
  have hvi : ∀ i ∈ Finset.univ, Integrable (v i) μ :=
    fun i _ => (hvc i).integrable_of_hasCompactSupport (hvk i)
  have hti : ∀ i ∈ Finset.univ, Integrable (v i ∘ T i) μ :=
    fun i _ => ((hvc i).comp (T i).continuous).integrable_of_hasCompactSupport
      ((hvk i).comp_homeomorph (T i))
  have uc : Continuous (fun x => u x ^ 2) := by simpa only [Pi.pow_def] using hu.pow 2
  have yc : Continuous (fun x => y x ^ 2) := by simpa only [Pi.pow_def] using hy.pow 2
  have hui : Integrable (fun x => u x ^ 2) μ :=
    uc.integrable_of_hasCompactSupport
      (hku.comp_left (g := fun t : ℝ => t^2) (by norm_num))
  have hyi : Integrable (fun x => y x ^ 2) μ :=
    yc.integrable_of_hasCompactSupport
      (hky.comp_left (g := fun t : ℝ => t^2) (by norm_num))
  have hsum : (∑ i, ∫ x, v i x ∂μ) ≤ B * (∫ x, u x ^ 2 ∂μ) := by
    rw [← integral_finsetSum _ hvi, ← integral_const_mul]
    apply integral_mono (integrable_finsetSum _ hvi) (hui.const_mul B)
    intro x
    change (∑ i, w i x * u x ^ 2) ≤ B * u x ^ 2
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hb x) (sq_nonneg _)
  have ht : (∫ x, ∑ i, (v i ∘ T i) x ∂μ) ≤ J * (B * ∫ x, u x ^ 2 ∂μ) := by
    rw [integral_finsetSum _ hti]
    apply le_trans _ (mul_le_mul_of_nonneg_left hsum hJ)
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ =>
      pullback_bound μ (T i) (T' i) (hd i) (hj i) (hvc i) (hvk i) (hvn i)
  have he : (∫ x, y x ^ 2 ∂μ) ≤ L ^ 2 * A * (J * (B * ∫ x, u x ^ 2 ∂μ)) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left ht (by positivity))
    rw [← integral_const_mul]
    apply integral_mono hyi ((integrable_finsetSum _ hti).const_mul _)
    intro x
    exact weighted_square (u := fun i => u (T i x)) (fun i => hw₀ i (T i x))
      (ha x) (hy₀ x) (hp x)
  unfold size
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, he.trans (le_of_eq ?_)⟩
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity),
    Real.sq_sqrt (integral_nonneg (fun x => sq_nonneg (u x)))]
  ring

end HaefligerThurston.Factor
