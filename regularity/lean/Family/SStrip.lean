import Family.SBase
import Family.SPolar
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! A rank-one stretch bounds the spherical mass of any equatorial strip. -/
noncomputable section
namespace HTFamily
open Metric MeasureTheory

variable {d : ℕ}

private def stripStretch (C : ℝ) (z : SDir d) : Matrix d :=
  ContinuousLinearMap.id ℝ (E d) + (innerSL ℝ z.val).smulRight (C • z.val)

private theorem stripStretch_det (C : ℝ) (z : SDir d) :
    (stripStretch C z).det = 1 + C := by
  let A := LinearMap.toSpanSingleton ℝ (E d) (C • z.val)
  let B := (innerSL ℝ z.val).toLinearMap
  let b := PiLp.basisFun 2 ℝ (I d)
  let c := Module.Basis.singleton Unit ℝ
  change LinearMap.det ((LinearMap.id : E d →ₗ[ℝ] E d) + A.comp B) = _
  rw [← LinearMap.det_toMatrix b, map_add, LinearMap.toMatrix_id,
    LinearMap.toMatrix_comp b c b, _root_.Matrix.det_one_add_mul_comm,
    ← LinearMap.toMatrix_comp c b c, ← LinearMap.toMatrix_id c, ← map_add,
    LinearMap.det_toMatrix, LinearMap.det_ring]
  change (1 : ℝ) + inner ℝ z.val ((1 : ℝ) • (C • z.val)) = _
  rw [one_smul, real_inner_smul_right, real_inner_self_eq_norm_sq, sDir_unit,
    one_pow, mul_one]

private theorem stripStretch_pos {C : ℝ} (hC : 0 < C) (z x : SDir d) :
    0 < ‖stripStretch C z x.val‖ := by
  have hker : LinearMap.ker (stripStretch C z).toLinearMap = ⊥ := by
    by_contra h
    have hd : (stripStretch C z).det = 0 := LinearMap.det_eq_zero_iff_ker_ne_bot.mpr h
    rw [stripStretch_det] at hd
    exact (add_pos zero_lt_one hC).ne' hd
  apply norm_pos_iff.mpr
  intro hx
  exact ne_of_mem_sphere x.property one_ne_zero (LinearMap.ker_eq_bot'.mp hker x.val hx)

private theorem stripStretch_bound {C τ : ℝ} (hC : 0 < C) (hτ : 0 < τ)
    (hτC : 2 * τ * C ≤ 1) (z x : SDir d) :
    sCap τ z x ≤ 2^(2*d) * (‖stripStretch C z x.val‖ ^ (2*d))⁻¹ := by
  by_cases hx : |inner ℝ x.val z.val| ≤ 2 * τ
  · have hn : ‖stripStretch C z x.val‖ ≤ 2 := by
      change ‖x.val + inner ℝ z.val x.val • (C • z.val)‖ ≤ 2
      refine (norm_add_le _ _).trans ?_
      rw [sDir_unit, norm_smul, norm_smul, sDir_unit, mul_one, Real.norm_of_nonneg hC.le,
        Real.norm_eq_abs, real_inner_comm x.val]
      have := (mul_le_mul_of_nonneg_right hx hC.le).trans hτC
      linarith
    have h1 : sCap τ z x ≤ 1 := max_le zero_le_one (min_le_left _ _)
    refine h1.trans ?_
    rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos (stripStretch_pos hC z x) _), one_mul]
    exact pow_le_pow_left₀ (norm_nonneg _) hn _
  · have h2 : 2 ≤ |inner ℝ x.val z.val| / τ := (le_div_iff₀ hτ).mpr (not_le.mp hx).le
    have h0 : sCap τ z x ≤ 0 := max_le le_rfl (min_le_of_right_le (sub_nonpos.mpr h2))
    exact h0.trans (by positivity)

/-- One strip width works for all normal directions. -/
theorem strip_small (d : ℕ) [NeZero d] {ε : ℝ} (he : 0 < ε) :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1 ∧ ∀ z : SDir d, sAvg (sCap τ z) ≤ ε := by
  let C := (2 : ℝ)^(2*d) / ε
  have hC : 0 < C := by unfold C; positivity
  let τ := min (1 : ℝ) (2 * C)⁻¹
  have ht : 0 < τ := lt_min zero_lt_one (by positivity)
  refine ⟨τ, ht, min_le_left _ _, fun z => ?_⟩
  have htC : 2 * τ * C ≤ 1 := by
    calc
      _ = τ * (2 * C) := by ring
      _ ≤ (2 * C)⁻¹ * (2 * C) := mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = 1 := inv_mul_cancel₀ (by positivity)
  have hd : 0 < (stripStretch C z).det := by rw [stripStretch_det]; positivity
  have hp := polar_integral (stripStretch C z) hd.ne'
  rw [abs_of_pos hd, stripStretch_det] at hp
  let : NeZero (sMeasure d) := ⟨(volume : Measure (E d)).toSphere_ne_zero⟩
  have harea : 0 < (sMeasure d).real Set.univ := measureReal_univ_pos
  have hint : Integrable (fun x : SDir d => (‖stripStretch C z x.val‖ ^ (2*d))⁻¹)
      (sMeasure d) := by
    by_contra h
    rw [integral_undef h] at hp
    exact (div_pos harea (add_pos zero_lt_one hC)).ne hp
  rw [sAvg, div_le_iff₀ harea]
  refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => le_max_left _ _)
    (hint.const_mul ((2 : ℝ)^(2*d))) (Filter.Eventually.of_forall (stripStretch_bound hC ht htC z))).trans ?_
  rw [integral_const_mul, hp]
  calc
    _ = (2 : ℝ)^(2*d) / (1+C) * (sMeasure d).real Set.univ := by unfold sMeasure; ring
    _ ≤ ε * (sMeasure d).real Set.univ := by
      apply mul_le_mul_of_nonneg_right _ harea.le
      rw [div_le_iff₀ (add_pos zero_lt_one hC), mul_add, mul_one]
      have eq : ε * C = (2 : ℝ)^(2*d) := by
        unfold C
        rw [mul_div_cancel₀ _ he.ne']
      rw [eq]
      exact le_add_of_nonneg_left he.le

end HTFamily
