import Pair.WPointDef
import Pair.WAvgs
import Pair.WSInterface
import Pair.FTotal

/-! Scalar bounds for proximity marks in the frequency-dependent probe. -/
noncomputable section
namespace HTPair.W.Point
open MeasureTheory Filter

variable {d : Shape}

def coeff (d : Shape) : ℝ := (2*(d.p:ℝ))⁻¹

lemma coeff_nonneg (d : Shape) : 0 ≤ coeff d := by unfold coeff; positivity

lemma coeff_le (d : Shape) : coeff d ≤ 1 := by
  have hp : (2:ℝ) ≤ d.p := by exact_mod_cast d.hp
  exact inv_le_one_of_one_le₀ (by linarith : 1 ≤ 2*(d.p:ℝ))

lemma near_range (n k : ℕ) (x y : E d) :
    0 ≤ near n k x y ∧ near n k x y ≤ 1 := by
  unfold near
  exact ⟨le_max_left _ _, max_le zero_le_one (sub_le_self _ (by unfold band wh; positivity))⟩

lemma near_large (n k : ℕ) (x y : E d) (h : ¬band n k * dist x y ≤ (n:ℝ)+1) :
    near n k x y = 0 := by
  have hp : 0 < (n:ℝ)+1 := by positivity
  exact max_eq_left (sub_nonpos.mpr ((le_div_iff₀ hp).mpr
    (by rw [one_mul]; exact (lt_of_not_ge h).le)))

lemma coeff_near (n k : ℕ) (x y : E d) :
    |coeff d * near n k x y| ≤ 1 := by
  obtain ⟨h0,h1⟩ := near_range n k x y
  rw [abs_mul, abs_of_nonneg h0, abs_of_nonneg (coeff_nonneg d)]
  exact (mul_le_of_le_one_right (coeff_nonneg d) h1).trans (coeff_le d)

lemma mask_pair_bound {F : Freq d → ℝ} {K : ℝ} (h : ∀ q, |F q| ≤ K) :
    |∫ q, F q ∂law d| ≤ K := by
  have h' : ∀ᵐ q ∂law d, ‖F q‖ ≤ K :=
    Eventually.of_forall fun q => by rw [Real.norm_eq_abs]; exact h q
  simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using
    norm_integral_le_of_norm_le_const h'

end HTPair.W.Point
