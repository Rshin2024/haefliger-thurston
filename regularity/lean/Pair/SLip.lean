import Pair.SBase
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! A common Lipschitz budget for the oscillatory quadrature tests. -/

noncomputable section
namespace HTPair.S

theorem cos_test {d : Shape} {C : ℝ} {F : Freq d → ℝ} (hC : 1 ≤ C) (h : Test C F)
    (n : ℕ) (k : Fin n) {y z : E d} (hyz : dist y z ≤ C) :
    Test (C + C * (wh n ^ 11 * C))
      (fun q => Real.cos (inner ℝ q.val (band n k.val • (y-z))) * F q) := by
  let w := band n k.val • (y-z)
  let g (q : Freq d) := Real.cos (inner ℝ q.val w)
  have h0 : 0 ≤ C := zero_le_one.trans hC
  have hn : 0 ≤ wh n := by unfold wh; positivity
  have hb : band n k.val ≤ wh n ^ 11 := by
    have hk : wh k.val ≤ wh n := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) k.isLt.le
    rw [band, pow_succ]
    exact mul_le_mul_of_nonneg_left hk (by positivity)
  have hw : ‖w‖ ≤ wh n ^ 11 * C := by
    have hp : 0 ≤ band n k.val := by unfold band wh; positivity
    rw [show w = band n k.val • (y-z) from rfl, norm_smul,
        Real.norm_of_nonneg hp, ← dist_eq_norm]
    exact mul_le_mul hb hyz dist_nonneg (by positivity)
  have hg (q : Freq d) : |g q| ≤ 1 := Real.abs_cos_le_one _
  have hl (q r : Freq d) : |g q - g r| ≤ dist q r * (wh n ^ 11 * C) := by
    apply (Real.abs_cos_sub_cos_le _ _).trans
    rw [← inner_sub_left, Subtype.dist_eq, dist_eq_norm]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hw (norm_nonneg _))
  constructor
  · intro q
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hg q)).trans
      ((h.1 q).trans (le_add_of_nonneg_right (by positivity)))
  · intro q r
    change |g q * F q - g r * F r| ≤ _
    refine (abs_sub_le _ (g q * F r) _).trans ?_
    rw [← mul_sub, ← sub_mul, abs_mul, abs_mul]
    calc
      _ ≤ 1 * (C * dist q r) + (dist q r * (wh n ^ 11 * C)) * C :=
        add_le_add (mul_le_mul (hg q) (h.2 q r) (abs_nonneg _) zero_le_one)
          (mul_le_mul (hl q r) (h.1 r) (abs_nonneg _) (by positivity))
      _ = _ := by ring

end HTPair.S
