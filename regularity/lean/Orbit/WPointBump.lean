import Orbit.WPointBand

/-! The bump may be evaluated on the first image alone, since the target
contains the proximity mark. No derivative bound on either actor is needed. -/
noncomputable section
namespace HTOrbit.W.Point
open HTOrbit.W

variable {d : Shape} {n : ℕ} {C η r β a L K K' : ℝ} {Ω : Type} [Fintype Ω]
    {u : Fin n → Ω → Tone d} {x₀ : E d} {G : Grid d n}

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

lemma cell_loss [Nonempty Ω] (hG : GridData x₀ r β a L G) (hu : ToneLaw n C η u)
    (hL : 1 ≤ L) (q : Cell d n) (i : Fin d.p) (x y : E d) (k : Fin n) :
    |G.bump q x * G.bump q y * pair u i x y k -
      G.bump q x^2 * (coeff d * near n k.val x y)| ≤
    noise u i x y k + bandLoss n k.val (dist x y) + L * (((n:ℝ)+1)/(wh n)^2) := by
  have hb : |G.bump q x * G.bump q y| ≤ 1 := by
    rw [abs_mul]
    exact mul_le_one₀ (hG.le _ _) (abs_nonneg _) (hG.le _ _)
  let T := coeff d * near n k.val x y
  let D := G.bump q x * G.bump q y
  let A := G.bump q x ^ 2
  rw [show D * pair u i x y k - A * T =
        D * (pair u i x y k - T) + (D - A) * T by ring]
  apply (abs_add_le _ _).trans
  refine add_le_add ?_ (bump_loss hG hL q x y k.val)
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) hb).trans (pair_loss hu i x y k)

lemma weight_loss [Nonempty Ω] (hG : GridData x₀ r β a L G) (hu : ToneLaw n C η u)
    (hL : 1 ≤ L) (hK : 0 ≤ K) (hK' : 0 ≤ K')
    (q : Cell d n) (i : Fin d.p) (x y : E d) (k : Fin n)
    {w v : ℝ} (hw : |w| ≤ K) (hv : |v| ≤ K') :
    |G.amp^2 * w * v * (G.bump q x * G.bump q y * pair u i x y k) -
      G.amp^2/(2*(d.p:ℝ)) * (G.bump q x^2 * near n k.val x y * w * v)| ≤
    a^2 * K * K' * (noise u i x y k + bandLoss n k.val (dist x y) +
      L * (((n:ℝ)+1)/(wh n)^2)) := by
  have hwv : |G.amp^2 * w * v| ≤ a^2 * K * K' := by
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _), hG.amp]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hw (sq_nonneg _)) hv (abs_nonneg _)
      (mul_nonneg (sq_nonneg _) hK)
  rw [show G.amp^2/(2*(d.p:ℝ)) * (G.bump q x^2 * near n k.val x y * w * v) =
      G.amp^2 * w * v * (G.bump q x^2 * (coeff d * near n k.val x y)) by
        unfold coeff; ring, ← mul_sub, abs_mul]
  exact mul_le_mul hwv (cell_loss hG hu hL q i x y k) (abs_nonneg _) (by positivity)

end HTOrbit.W.Point
