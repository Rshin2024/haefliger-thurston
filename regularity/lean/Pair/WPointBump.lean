import Pair.WPointBand

/-! The bump may be evaluated on the first image alone, since the target
contains the proximity mark. No derivative bound on either actor is needed. -/
noncomputable section
namespace HTPair.W.Point
open MeasureTheory

variable {d : Shape} {n : ℕ} {r β a L K : ℝ}
    {x₀ : E d} {G : Grid d n}

lemma bump_loss (hG : GridData x₀ r β a L G) (hL : 1 ≤ L)
    (q : Cell d n) (x y : E d) (k : ℕ) :
    |(G.bump q x * G.bump q y - (G.bump q x)^2) * (coeff d * near n k x y)| ≤
      L * (((n:ℝ)+1) / (wh n)^2) := by
  have hL' : 0 ≤ L := zero_le_one.trans hL
  by_cases hd : band n k * dist x y ≤ (n:ℝ)+1
  · have hdist : wh n^8 * dist x y ≤ ((n:ℝ)+1)/(wh n)^2 := by
      have hw : 1 ≤ wh k := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)
      have hp : 0 < wh n := by unfold wh; positivity
      rw [le_div_iff₀ (by positivity)]
      calc
        _ = wh n^10 * dist x y := by ring
        _ ≤ band n k * dist x y :=
          mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hw) dist_nonneg
        _ ≤ _ := hd
    rw [sq, ← mul_sub, abs_mul, abs_mul]
    apply (mul_le_of_le_one_right (by positivity) (coeff_near _ _ _ _)).trans
    apply (mul_le_of_le_one_left (abs_nonneg _) (hG.le q x)).trans
    rw [abs_sub_comm]
    exact (hG.bump_lip q x y).trans
      ((mul_assoc _ _ _).le.trans (mul_le_mul_of_nonneg_left hdist hL'))
  · rw [near_large _ _ x y hd, mul_zero, mul_zero, abs_zero]
    exact mul_nonneg hL' (by positivity)

/-- The conditional covariance carries its own error. Only the replacement
of the second bump by the first needs the sup bound on the mask product. -/
lemma cell_loss (hG : GridData x₀ r β a L G) (hL : 1 ≤ L)
    (q : Cell d n) (x y : E d) (k : ℕ)
    (U : ℝ) (F : Freq d → ℝ) (hF : ∀ b, |F b| ≤ K) :
    |G.amp^2 * (G.bump q x * G.bump q y * U) -
      G.amp^2/(2*(d.p:ℝ)) * (G.bump q x^2 * near n k x y * (∫ b, F b ∂law d))| ≤
    a^2 * (|U - coeff d * near n k x y * (∫ b, F b ∂law d)| +
      K * (L * (((n:ℝ)+1)/(wh n)^2))) := by
  have hb : |G.bump q x * G.bump q y| ≤ 1 := by
    rw [abs_mul]
    exact mul_le_one₀ (hG.le _ _) (abs_nonneg _) (hG.le _ _)
  let T := coeff d * near n k x y
  let D := G.bump q x * G.bump q y
  let A := G.bump q x ^ 2
  let M := ∫ b, F b ∂law d
  rw [show G.amp^2 * (D * U) - G.amp^2/(2*(d.p:ℝ)) * (A * near n k x y * M) =
        G.amp^2 * (D * (U - T * M) + M * ((D - A) * T)) by
          unfold T coeff; ring, abs_mul, abs_of_nonneg (sq_nonneg _), hG.amp]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply (abs_add_le _ _).trans
  rw [abs_mul D _, abs_mul M _]
  exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) hb)
    (mul_le_mul (mask_pair_bound hF) (bump_loss hG hL q x y k) (abs_nonneg _)
      ((abs_nonneg _).trans (mask_pair_bound hF)))

end HTPair.W.Point
