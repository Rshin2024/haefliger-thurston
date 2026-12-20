import Gap.WPart
import Gap.WVSplit

/-! # Bessel bound for the one-coordinate integral coefficients -/
noncomputable section
namespace Gap.W
open MeasureTheory

variable {δ e : ℝ} {n : ℕ}

theorem part_bessel (S : ScalarData δ e) (hb : ScalarBounds S)
    {f : X (n+1) → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f) :
    (∑ j, ∫ y, (part S j f y)^2) ≤ 2 * (∫ x, (f x)^2) := by
  have hi : Integrable (fun x => (f x)^2) :=
    (hf.memLp_of_hasCompactSupport hfc).integrable_sq
  have hj (j : S.J) : Integrable (fun y => (part S j f y)^2) :=
    ((part_cont S j hf hfc).memLp_of_hasCompactSupport (part_compact S j hfc)).integrable_sq
  rw [← integral_finsetSum _ (fun j _ => hj j),integral_cons _ hi,← integral_const_mul]
  apply integral_mono (integrable_finsetSum _ (fun j _ => hj j))
    ((integrable_cons hi).integral_prod_right.const_mul 2)
  intro y
  exact hb.bessel (fun t => f (Fin.cons t y)) (f_cont_left hf y) (f_compact_left hfc y)

end Gap.W
