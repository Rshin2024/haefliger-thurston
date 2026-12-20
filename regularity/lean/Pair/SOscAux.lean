import Pair.SBase
import Mathlib.MeasureTheory.Group.Integral

/-! Cancellation by a half-period translation on the ambient Euclidean space. -/
namespace HTPair.S

open MeasureTheory

variable {d : Shape}

/-- Translating by half a period reverses the sign of the cosine. -/
theorem cos_shift_bound {f : E d → ℝ} (hf : Integrable f) (v u : E d)
    (hu : inner ℝ u v = Real.pi) :
    2 * |∫ x, Real.cos (inner ℝ x v) * f x| ≤ ∫ x, |f x - f (x+u)| := by
  let g (x : E d) := Real.cos (inner ℝ x v)
  have gc : Continuous g := by unfold g; fun_prop
  have gb : ∀ᵐ x ∂volume, ‖g x‖ ≤ 1 :=
    Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]
      exact Real.abs_cos_le_one _
  have hfu : Integrable (fun x => f (x+u)) := hf.comp_add_right u
  have hflip (x : E d) : g (x+u) = -g x := by
    unfold g
    rw [inner_add_left,hu,Real.cos_add_pi]
  have hs : (∫ x, g x * f (x+u)) = -(∫ x, g x * f x) := by
    have e := integral_add_right_eq_self (μ := volume) (fun x => g x * f x) u
    simp only [hflip, neg_mul, integral_neg] at e
    exact neg_eq_iff_eq_neg.mp e
  have he : |∫ x, g x * (f x - f (x+u))| = 2 * |∫ x, g x * f x| := by
    simp_rw [mul_sub]
    rw [integral_sub (hf.bdd_mul gc.aestronglyMeasurable gb)
      (hfu.bdd_mul gc.aestronglyMeasurable gb), hs, sub_neg_eq_add, ← two_mul,
      abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  rw [← he]
  apply abs_integral_le_integral_abs.trans
  apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
    (hf.sub hfu).abs
  exact Filter.Eventually.of_forall fun x => by
    change |g x * (f x - f (x+u))| ≤ |f x - f (x+u)|
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)

private theorem half_period {v : E d} (hv : v ≠ 0) :
    ∃ u : E d, inner ℝ u v = Real.pi ∧ ‖u‖ * ‖v‖ = Real.pi := by
  have h2 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
  refine ⟨(Real.pi / ‖v‖^2) • v, ?_, ?_⟩
  · rw [real_inner_smul_left,real_inner_self_eq_norm_sq,div_mul_cancel₀ _ h2]
  · rw [norm_smul,Real.norm_of_nonneg (by positivity),mul_assoc,← sq,div_mul_cancel₀ _ h2]

theorem osc_decay_of_shift {C : ℝ} {F : Freq d → ℝ} (hC : 1 ≤ C)
    (hf : Integrable (ext0 F)) (hm : 0 < volume.real (window d)) (v : E d)
    (he : volume.real (window d) * osc v F =
      ∫ x : E d, Real.cos (inner ℝ x v) * ext0 F x)
    (hs : ∀ u : E d, (∫ x, |ext0 F x - ext0 F (x+u)|) ≤
       C * (1 + 8*(d.n:ℝ)) * ‖u‖ * volume.real (window d)) :
    |osc v F| * ‖v‖ ≤ cost d C := by
  by_cases hv : v = 0
  · rw [hv,norm_zero,mul_zero,cost]
    positivity
  obtain ⟨u,hu,hn⟩ := half_period hv
  have hb := (cos_shift_bound hf v u hu).trans (hs u)
  rw [← he,abs_mul,abs_of_pos hm] at hb
  apply le_of_mul_le_mul_left _ hm
  calc
    _ = volume.real (window d) * |osc v F| * ‖v‖ := (mul_assoc _ _ _).symm
    _ ≤ C * (1 + 8*(d.n:ℝ)) * ‖u‖ * volume.real (window d) * ‖v‖ :=
      mul_le_mul_of_nonneg_right
        ((le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 2)).trans hb)
        (norm_nonneg _)
    _ = volume.real (window d) * (‖u‖ * ‖v‖ * C * (1 + 8*(d.n:ℝ))) := by ring
    _ = _ := by rw [hn,cost]

end HTPair.S
