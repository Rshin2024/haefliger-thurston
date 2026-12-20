import Gap.SBase

/-! Denominator control and tangent errors at a real projective fixed point. -/

noncomputable section
namespace Gap.S

variable {N X R r x u : ℝ} {A : Mat ℝ}

private theorem root_factor (hd : A.det = 1) (hr : Root A N R r) :
    (A.a - A.c*r) * A.den r = 1 := by
  calc
    _ = A.det + A.c * quad A r := by unfold Mat.den Mat.det quad; ring
    _ = 1 := by rw [hd, hr.eq, mul_zero, add_zero]

private theorem root_size (hd : A.det = 1) (hb : A.Bound X) (hr : Root A N R r) :
    |A.a - A.c*r| ≤ 2*X := by
  have he : A.a + A.d = A.a - A.c*r + A.den r := by unfold Mat.den; ring
  calc
    _ ≤ |A.a + A.d| := by
      apply (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mp
      rw [sq_abs, sq_abs, he]
      nlinarith only [root_factor hd hr, sq_nonneg (A.den r)]
    _ ≤ |A.a| + |A.d| := abs_add_le _ _
    _ ≤ 2*X := by linarith only [hb.1, hb.2.2.2]

private theorem tangent_factor (hr : Root A N R r)
    (hxr : A.den x ≠ 0) (hrr : A.den r ≠ 0) :
    A.mob x - tangent A r x =
      (A.a - A.c*r) * (x-r) * ((A.den x)⁻¹ - (A.den r)⁻¹) := by
  have hnum : A.a*x + A.b = r * A.den x + (A.a - A.c*r) * (x-r) := by
    have hq := hr.eq
    unfold quad at hq
    unfold Mat.den
    linarith only [hq]
  have hm : A.mob x = r + (A.a - A.c*r) * (x-r) * (A.den x)⁻¹ := by
    rw [Mat.mob, div_eq_mul_inv, hnum, add_mul, mul_assoc r,
      mul_inv_cancel₀ hxr, mul_one]
  have hs : A.a - A.d - 2*A.c*r = A.a - A.c*r - A.den r := by
    unfold Mat.den
    ring
  rw [hm, tangent, slope, hs, div_eq_mul_inv,
    sub_mul _ (A.den r) (A.den r)⁻¹, mul_inv_cancel₀ hrr]
  ring

theorem tangent_bounds (h : Params N X R) (hd : A.det = 1) (hb : A.Bound X)
    (hr : Root A N R r) (hx : |x-r| ≤ R) :
    |A.den r|⁻¹ ≤ 8*X ∧ |A.den x|⁻¹ ≤ 16*X ∧
    |(|A.den x|⁻¹ - |A.den r|⁻¹)| ≤ 128*X^3*R ∧
    |A.mob x - tangent A r x| ≤ 272*X^4*R^2 := by
  have hX : 0 < X := zero_lt_one.trans_le h.x
  have hR := h.r
  have hrr : A.den r ≠ 0 := by
    intro hz
    have he := root_factor hd hr
    rw [hz, mul_zero] at he
    exact zero_ne_one he
  have ha := root_size hd hb hr
  have hl : 1 ≤ 8*X * |A.den r| := by
    calc
      1 = |A.a - A.c*r| * |A.den r| := by rw [← abs_mul, root_factor hd hr, abs_one]
      _ ≤ 8*X * |A.den r| :=
        mul_le_mul_of_nonneg_right (by linarith only [ha, hX]) (abs_nonneg _)
  have hri := (inv_le_iff_one_le_mul₀ (abs_pos.mpr hrr)).mpr hl
  have hh : |A.den r - A.den x| ≤ X*R := by
    rw [show A.den r - A.den x = A.c*(r-x) by unfold Mat.den; ring,
      abs_mul, abs_sub_comm r x]
    exact mul_le_mul hb.2.2.1 hx (abs_nonneg _) hX.le
  have he : |A.den r| - |A.den x| ≤ X*R :=
    (le_abs_self _).trans ((abs_abs_sub_abs_le_abs_sub _ _).trans hh)
  have hlx : 1 ≤ 16*X * |A.den x| := by
    linarith only [hl, mul_le_mul_of_nonneg_left he hX.le, h.tiny]
  have hxr : A.den x ≠ 0 := by
    intro hz
    rw [hz, abs_zero, mul_zero] at hlx
    exact (not_le.mpr zero_lt_one) hlx
  have hxi := (inv_le_iff_one_le_mul₀ (abs_pos.mpr hxr)).mpr hlx
  have hdiff : |(A.den x)⁻¹ - (A.den r)⁻¹| ≤ 128*X^3*R := by
    rw [inv_sub_inv' hxr hrr, abs_mul, abs_mul, abs_inv, abs_inv]
    calc
      _ ≤ (16*X)*(X*R)*(8*X) :=
        mul_le_mul (mul_le_mul hxi hh (abs_nonneg _) (by positivity)) hri
          (by positivity) (by positivity)
      _ = _ := by ring
  refine ⟨hri, hxi, ?_, ?_⟩
  · rw [← abs_inv, ← abs_inv]
    exact (abs_abs_sub_abs_le_abs_sub _ _).trans hdiff
  · rw [tangent_factor hr hxr hrr, abs_mul, abs_mul]
    calc
      _ ≤ (2*X)*R*(128*X^3*R) :=
        mul_le_mul (mul_le_mul ha hx (abs_nonneg _) (by positivity)) hdiff
          (abs_nonneg _) (by positivity)
      _ = 256*X^4*R^2 := by ring
      _ ≤ 272*X^4*R^2 := by gcongr; norm_num

private theorem tangent_cut_lip (u r : ℝ) : |cut u - cut r| ≤ |u-r| := by
  unfold cut
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ ?_)
  · rw [sub_self, abs_zero]
    exact abs_nonneg _
  refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ ?_)
  · rw [sub_self, abs_zero]
    exact abs_nonneg _
  rw [show 5 - |u| - (5 - |r|) = |r| - |u| by ring, abs_sub_comm |r| |u|]
  exact abs_abs_sub_abs_le_abs_sub _ _

theorem amplitude_diff (h : Params N X R) (hd : A.det = 1) (hb : A.Bound X)
    (hr : Root A N R r) (hx : |x-r| ≤ R) (hu : |u-x| ≤ 1/N) :
    |cut u * |A.den x|⁻¹ - cut r * |A.den r|⁻¹| ≤ 160*X^3*R := by
  obtain ⟨_, hi, he, _⟩ := tangent_bounds h hd hb hr hx
  have hX : 0 < X := zero_lt_one.trans_le h.x
  have hR := h.r
  have hN : 0 < N := zero_lt_one.trans_le h.n
  have hn : 1/N ≤ R := (div_le_iff₀ hN).mpr (by rw [mul_comm]; exact h.width)
  have hl : |cut u - cut r| ≤ 2*R := by
    refine (tangent_cut_lip u r).trans ((abs_sub_le u x r).trans ?_)
    linarith only [hu, hx, hn]
  have hc : |cut r| ≤ 1 := by
    unfold cut
    rw [abs_of_nonneg (le_max_left ..)]
    exact max_le zero_le_one (min_le_left ..)
  calc
    _ ≤ |cut u * |A.den x|⁻¹ - cut r * |A.den x|⁻¹| +
        |cut r * |A.den x|⁻¹ - cut r * |A.den r|⁻¹| := abs_sub_le _ _ _
    _ = |cut u - cut r| * |A.den x|⁻¹ +
        |cut r| * |(|A.den x|⁻¹ - |A.den r|⁻¹)| := by
      rw [← sub_mul, ← mul_sub, abs_mul, abs_mul,
        abs_of_nonneg (show 0 ≤ |A.den x|⁻¹ from inv_nonneg.mpr (abs_nonneg _))]
    _ ≤ 2*R * (16*X^3) + 1*(128*X^3*R) := by
      have hX3 : X ≤ X^3 := le_self_pow₀ h.x (by decide)
      exact add_le_add (mul_le_mul hl (hi.trans (by gcongr)) (by positivity) (by positivity))
        (mul_le_mul hc he (abs_nonneg _) zero_le_one)
    _ = _ := by ring

end Gap.S
