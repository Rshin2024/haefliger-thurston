import Gap.GInterval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Pointwise Haar increments of the bilinear interval average -/
noncomputable section
namespace Gap
open MeasureTheory
open scoped InnerProductSpace

private theorem indIco_split {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    indIco a c = indIco a b + indIco b c := by
  apply Lp.ext
  filter_upwards [indIco_ae a c, indIco_ae a b, indIco_ae b c,
    Lp.coeFn_add (indIco a b) (indIco b c)] with t ht hl hr ha
  rw [ht, ← Set.Ico_union_Ico_eq_Ico hab hbc,
    Set.indicator_union_of_disjoint Set.Ico_disjoint_Ico_same,
    ha, Pi.add_apply, hl, hr]

/-- The scaled product of Haar coefficients is the gain in the mean product
when passing from one interval to its two equal halves. -/
theorem mean_haar {N : ℝ} (hN : 0 < N) (x y : H) (u : ℝ) :
    N * (⟪x,haarℓ N u⟫_ℝ * ⟪y,haarℓ N u⟫_ℝ) =
      (mean (2*N) x u * mean (2*N) y u +
        mean (2*N) x (u + 1/(2*N)) * mean (2*N) y (u + 1/(2*N))) / 2 -
      mean N x u * mean N y u := by
  have he : u + 1/(2*N) + 1/(2*N) = u + 1/N := by
    rw [add_assoc, ← two_mul]
    congr 1
    field_simp
  have hhalf : 0 ≤ 1/(2*N) := by positivity
  have hs : indIco u (u+1/N) = indIco u (u+1/(2*N)) + indIco (u+1/(2*N)) (u+1/N) :=
    indIco_split (le_add_of_nonneg_right hhalf) (he ▸ le_add_of_nonneg_right hhalf)
  simp only [mean_inner, interval, haarℓ, he, hs, real_inner_smul_right, inner_add_right,
    inner_sub_right]
  rw [mul_mul_mul_comm (Real.sqrt N) _ (Real.sqrt N) _, Real.mul_self_sqrt hN.le]
  ring

end Gap
