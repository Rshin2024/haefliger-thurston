import Family.RAggregate
import Family.RJet
import Family.RMatrixDefs
import Family.RSingle
import Family.CDet

/-! A term of the tensor telescoping sum is a directional curl against an exact
first derivative. Its integral loses one full power of the phase frequency. -/
noncomputable section
namespace HTFamily
open MeasureTheory
open scoped ContDiff

abbrev CurlIndex (d : ℕ) := Ind d × Fin d × I d

variable {d : ℕ}

def rPiece (g b : D d) (t : Tone d) (i : Fin 2) (w c : Scalar d)
    (u : CurlIndex d) (y : E d) : ℝ :=
  w y * c y * t.eval i (b y) *
    (form g y u.1 * rQ b t.θ y u.2.2 -
     form g y (Function.update u.1 u.2.1 u.2.2) * rQ b t.θ y (u.1 u.2.1))

theorem r_piece_bound [NeZero d] {n : ℕ} {g b : D d} {t : Tone d}
    (i : Fin 2) {w c : Scalar d} (u : CurlIndex d)
    {M L C K : ℝ} (hg : ctrl K g) (hb : ContDiff ℝ 1 (b : E d → E d))
    (hM : 0 ≤ M) (hL : 0 ≤ L) (hC : 0 ≤ C)
    (hgM : ∀ y, ‖form g y‖ ≤ M) (ht : Valid n t)
    (hw : ∀ y, |w y| ≤ L) (hwL : ∀ x y, |w x - w y| ≤ L * dist x y)
    (hc : ContDiff ℝ 1 c) (hcs : HasCompactSupport c)
    (hcA : ∀ y, |c y| ≤ C) (hcD : ∀ y, ‖fderiv ℝ c y‖ ≤ C * wh n ^ 8) :
    Integrable (rPiece g b t i w c u) ∧
      |∫ y, rPiece g b t i w c u y| ≤
      4 * (((2*d : ℕ) : ℝ)*M) * L * C / (wh n)^2 * (volume (tsupport c)).toReal := by
  have hu : 1 ≤ wh n := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hp : 0 < wh n := zero_lt_one.trans_le hu
  by_cases hi : i = t.color
  · obtain ⟨f, hf, he, hbound⟩ := r_jet_form g hg.log_regular u.1 u.2.1
    have hfM (y) : ‖fderiv ℝ f y‖ ≤ ((2*d : ℕ) : ℝ)*M :=
      (hbound y).trans (mul_le_mul_of_nonneg_left (hgM y) (by positivity))
    have he' (y) : fderiv ℝ f y (basis (u.1 u.2.1)) = form g y u.1 := by
      simpa only [Function.update_eq_self] using he y (u.1 u.2.1)
    constructor
    · have hwc : Continuous w := by
        apply LipschitzWith.continuous (K := ⟨L, hL⟩)
        apply LipschitzWith.of_dist_le_mul
        intro x y
        rw [Real.dist_eq]
        exact hwL x y
      have hq (j : I d) : Continuous (fun y => rQ b t.θ y j) :=
        continuous_const.inner ((hb.continuous_fderiv (by simp)).clm_apply continuous_const)
      have hcos : Continuous (fun y => t.eval i (b y)) := by
        simp only [Tone.eval, hi, ↓reduceIte]
        exact Real.continuous_cos.comp ((continuous_const.mul
          (continuous_const.inner hb.continuous)).add continuous_const)
      have hec : Continuous (fun y => form g y u.1) := by
        simp_rw [← he']
        exact (hf.continuous_fderiv (by simp)).clm_apply continuous_const
      have hfc : Continuous (fun y => form g y (Function.update u.1 u.2.1 u.2.2)) := by
        simp_rw [← he]
        exact (hf.continuous_fderiv (by simp)).clm_apply continuous_const
      have hpw : Continuous (rPiece g b t i w c u) :=
        ((hwc.mul hc.continuous).mul hcos).mul
          ((hec.mul (hq _)).sub (hfc.mul (hq _)))
      apply hpw.integrable_of_hasCompactSupport
      exact HasCompactSupport.intro hcs.isCompact fun y hy =>
        by simp [rPiece, image_eq_zero_of_notMem_tsupport hy]
    · have hρ : 0 < t.ρ := lt_of_lt_of_le (by positivity) ht.low
      have h := curl_single hf hfM hw hwL hc hcs hcA hcD hb hρ t.θ t.phase
        (u.1 u.2.1) u.2.2
      rw [show (fun y => rPiece g b t i w c u y) =
        fun y => w y * c y * Real.cos (t.ρ * inner ℝ t.θ (b y) + t.phase) *
          (fderiv ℝ f y (basis (u.1 u.2.1)) * rQ b t.θ y u.2.2 -
            fderiv ℝ f y (basis u.2.2) * rQ b t.θ y (u.1 u.2.1)) by
              funext y
              rw [he', he]
              simp only [rPiece, Tone.eval, hi, ↓reduceIte]]
      exact h.trans (mul_le_mul_of_nonneg_right
        (r_freq_cost hu ht.low (by positivity) hL hC) ENNReal.toReal_nonneg)
  · have he : rPiece g b t i w c u = 0 := by
      funext y
      simp [rPiece, Tone.eval, hi]
    rw [he]
    constructor
    · exact integrable_zero _ _ _
    · simp only [Pi.zero_apply, integral_zero, abs_zero]
      positivity

end HTFamily
