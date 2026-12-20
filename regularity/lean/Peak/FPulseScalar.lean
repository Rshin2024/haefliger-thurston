import Peak.FTotal
import Peak.QPulse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! The scalar factor of a single masked tone, in units of the frequency band. -/
noncomputable section
namespace Peak.Q

variable {d : Shape} {n : ℕ} {G : Grid d n} {x : E d} {r β a L : ℝ}

def scalar (G : Grid d n) (q : Cell d n) (t : Tone d) (i : Fin d.p)
    (W : Weight d) (x : E d) :=
  G.amp * G.bump q x * W t.band x * t.eval i x

private theorem eval_le_one (t : Tone d) (i : Fin d.p) (v : E d) : |t.eval i v| ≤ 1 := by
  unfold Tone.eval
  split
  · exact Real.abs_cos_le_one _
  · simp

private theorem eval_sub_le {t : Tone d} (ht : Valid n t) (i : Fin d.p) (v w : E d) :
    |t.eval i v - t.eval i w| ≤ 2 * (band n t.band * dist v w) := by
  have hρ : 0 ≤ t.ρ := (pow_nonneg (by unfold wh; positivity) 10).trans ht.low
  by_cases hi : i = t.color
  · simp only [Tone.eval, ite_eq_left hi]
    apply (Real.abs_cos_sub_cos_le _ _).trans
    rw [add_sub_add_right_eq_sub, ← mul_sub, ← inner_sub_right, abs_mul,
      abs_of_nonneg hρ, ← mul_assoc]
    refine mul_le_mul ht.ceil ?_ (abs_nonneg _) (hρ.trans ht.ceil)
    simpa only [ht.unit, one_mul, dist_eq_norm] using abs_real_inner_le_norm t.θ (v-w)
  · simp only [Tone.eval, ite_eq_right hi, sub_self, abs_zero]
    unfold band wh
    positivity

private theorem product_diff {x y u v : ℝ} (hu : |u| ≤ 1) (hy : |y| ≤ 1) :
    |x * u - y * v| ≤ |x - y| + |u - v| := by
  rw [show x * u - y * v = (x-y) * u + y * (u-v) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) hu)
    (mul_le_of_le_one_left (abs_nonneg _) hy)

theorem scalar_bound (hG : GridData x r β a L G) (ha : 0 < a)
    {t : Tone d} {W : Weight d} (hw : ∀ y, |W t.band y| ≤ 1)
    (q : Cell d n) (i : Fin d.p) (v : E d) :
    |scalar G q t i W v| ≤ a := by
  rw [scalar, hG.amp, abs_mul, abs_mul, abs_mul, abs_of_pos ha]
  exact (mul_le_of_le_one_right (by positivity) (eval_le_one t i v)).trans
    ((mul_le_of_le_one_right (by positivity) (hw v)).trans
      (mul_le_of_le_one_right ha.le (hG.le q v)))

theorem scalar_diff (hG : GridData x r β a L G) (ha : 0 < a) (hL : 1 ≤ L)
    {t : Tone d} (ht : Valid n t) {W : Weight d} (hw : ∀ y, |W t.band y| ≤ 1)
    (hl : ∀ y z, |W t.band y - W t.band z| ≤ band n t.band * dist y z)
    (q : Cell d n) (i : Fin d.p) (v w : E d) :
    |scalar G q t i W v - scalar G q t i W w| ≤ a * (L+3) * (band n t.band * dist v w) := by
  have hwh (m : ℕ) : 1 ≤ wh m := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)
  have hfreq : wh n ^ 8 ≤ band n t.band :=
    (pow_le_pow_right₀ (hwh n) (by decide : 8 ≤ 10)).trans
      (le_mul_of_one_le_right (pow_nonneg (zero_le_one.trans (hwh n)) _) (hwh t.band))
  have hb : |G.bump q v - G.bump q w| ≤ L * (band n t.band * dist v w) := by
    rw [← mul_assoc]
    exact (hG.bump_lip q v w).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfreq (zero_le_one.trans hL))
        dist_nonneg)
  have hbw : |G.bump q w * W t.band w| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hw w)).trans (hG.le q w)
  simp only [scalar, hG.amp, mul_assoc a]
  rw [← mul_sub, abs_mul, abs_of_pos ha]
  apply (mul_le_mul_of_nonneg_left
    ((product_diff (eval_le_one t i v) hbw).trans
      (add_le_add ((product_diff (hw v) (hG.le q w)).trans (add_le_add hb (hl v w)))
        (eval_sub_le ht i v w))) ha.le).trans_eq
  ring

end Peak.Q
