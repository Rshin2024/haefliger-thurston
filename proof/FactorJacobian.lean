import FactorLip
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Order-independent derivative and Jacobian constants

The determinant estimate compares images of the unit ball with a ball
of radius equal to the operator bound, using additive Haar measure.
-/

noncomputable section
namespace HaefligerThurston.Factor.Geometry
open Set Metric MeasureTheory
open scoped ContDiff

def rate (j : ℕ) := 2*((2:ℝ)^j-1)

lemma rate_nn (j : ℕ) : 0 ≤ rate j :=
  mul_nonneg (by norm_num) (sub_nonneg.mpr (one_le_pow₀ (by norm_num)))

lemma power_bound {ε : ℝ} (he : 0 ≤ ε) (he' : ε ≤ 1/2) (j : ℕ) :
    (1+2*ε)^j ≤ 1+rate j * ε := by
  induction j with
  | zero => simp [rate]
  | succ j ih =>
    have h : rate (j+1) = 2*rate j + 2 := by unfold rate; rw [pow_succ]; ring
    rw [pow_succ,h]
    apply (mul_le_mul_of_nonneg_right ih (by positivity : 0 ≤ 1+2*ε)).trans
    have h1 := mul_le_mul_of_nonneg_left he' (mul_nonneg (rate_nn j) he)
    linarith only [h1]

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [μ.IsAddHaarMeasure]

include μ in
lemma det_bound (A : X →L[ℝ] X) {M : ℝ} (hA : ‖A‖ ≤ M) :
    |A.det| ≤ M ^ Module.finrank ℝ X := by
  have hm := (norm_nonneg _).trans hA
  let K := closedBall (0:X) 1
  have hs : A '' K ⊆ closedBall (0:X) M := by
    rintro _ ⟨x,hx,rfl⟩
    rw [mem_closedBall_zero_iff] at hx ⊢
    simpa using A.le_of_opNorm_le_of_le hA hx
  have hp : 0 < μ.real K :=
    ENNReal.toReal_pos (measure_closedBall_pos μ _ zero_lt_one).ne'
      (isCompact_closedBall _ _).measure_lt_top.ne
  have hh := measureReal_mono (μ := μ) hs (isCompact_closedBall _ _).measure_lt_top.ne
  rw [μ.addHaar_real_closedBall' _ hm] at hh
  have he : μ.real (A '' K) = |A.det| * μ.real K := by
    rw [measureReal_def, μ.addHaar_image_continuousLinearMap, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (abs_nonneg _)]
    rfl
  rw [he] at hh
  exact le_of_mul_le_mul_right hh hp

namespace Data

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  {a : Atlas Y} {δ η ε : ℝ} {g : Y → Y} (b : Data a δ η ε g)

lemma T_smooth (i : Fin a.m) :
    ContDiff ℝ ∞ (⇑(b.T i)) ∧ ContDiff ℝ ∞ (⇑(b.T i).symm) := by
  let A := affine b.δpos.le (a.p i)
  have hA : ContDiff ℝ ∞ (⇑A) := (contDiff_id.const_smul (1+δ)).sub contDiff_const
  have hA' : ContDiff ℝ ∞ (⇑A.symm) :=
    (contDiff_id.add contDiff_const).const_smul (1+δ)⁻¹
  obtain ⟨hq,hq'⟩ := b.Qs i.castSucc
  obtain ⟨hp,hp'⟩ := b.product_smooth i.val
  exact ⟨hq'.comp (hA'.comp hp),hp'.comp (hA.comp hq)⟩

theorem derivative_bound (i : Fin a.m) (x : Y) :
    ‖fderiv ℝ (b.T i) x‖ ≤ (1 + rate (2*a.m+1)*ε)/(1+δ) := by
  have he := b.εpos
  have hd := b.δpos
  apply (b.T_lip i).1.deriv x |>.trans
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply le_trans _ (power_bound he b.εsmall _)
  exact pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity)) (by omega)

variable [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
  (ν : Measure Y) [ν.IsAddHaarMeasure]

include ν in
theorem jacobian_bound (i : Fin a.m) (x : Y) :
    |(fderiv ℝ (b.T i).symm x).det| ≤
      (1+δ)^(Module.finrank ℝ Y) * (1 + rate ((2*a.m+1)*Module.finrank ℝ Y)*ε) := by
  have he := b.εpos
  have hd := b.δpos
  apply (det_bound ν _ ((b.T_lip i).2.deriv x)).trans
  rw [mul_pow, ← pow_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply le_trans _ (power_bound he b.εsmall _)
  exact pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity))
    (Nat.mul_le_mul_right _ (by omega))

end Data
end HaefligerThurston.Factor.Geometry
