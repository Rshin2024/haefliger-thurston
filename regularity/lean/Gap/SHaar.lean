import Gap.SHaarBase

/-! # The L¹ translation estimate for the scalar Haar function -/
noncomputable section
namespace Gap.S
open MeasureTheory Set

private def stepAt (c u a x : ℝ) : ℝ := if u + a ≤ x then c else 0

private lemma step_window {a b : ℝ} (hab : a ≤ b) (c u x : ℝ) :
    (if u+a ≤ x ∧ x < u+b then c else 0) =
      stepAt c u a x - stepAt c u b x := by
  unfold stepAt
  by_cases hb : u+b ≤ x
  · have ha : u+a ≤ x := by linarith
    simp [ha, hb, not_lt.mpr hb]
  · simp [hb, lt_of_not_ge hb]

private lemma haar_steps {N : ℝ} (hn : 0 < N) (u x : ℝ) :
    haar N u x =
      (stepAt (Real.sqrt N) u 0 x - stepAt (Real.sqrt N) u (1/(2*N)) x) -
      (stepAt (Real.sqrt N) u (1/(2*N)) x - stepAt (Real.sqrt N) u (1/N) x) := by
  rw [haar_ico, ← step_window (show 0 ≤ 1/(2*N) by positivity),
    ← step_window (one_div_le_one_div_of_le hn (show N ≤ 2*N by linarith))]
  simp only [add_zero, indicator, mem_Ico]

private def strip (c x y a : ℝ) : ℝ → ℝ :=
  (Ioc (x-a) (y-a)).indicator (fun _ => c)

private lemma strip_steps {x y : ℝ} (hxy : x ≤ y) (c u a : ℝ) :
    stepAt c u a y - stepAt c u a x = strip c x y a u := by
  unfold stepAt strip
  by_cases hx : u+a ≤ x
  · have hy := hx.trans hxy
    have hx' : u ≤ x-a := by linarith
    simp [hx, hy, indicator, not_lt.mpr hx']
  · have hx' : x-a < u := by linarith
    simp [hx, hx', indicator, le_sub_iff_add_le]

private lemma strip_int (c x y a : ℝ) : Integrable (strip c x y a) :=
  (integrableOn_const measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc

private lemma strip_area {x y : ℝ} (hxy : x ≤ y) (c a : ℝ) :
    (∫ u, strip c x y a u) = c * (y-x) := by
  unfold strip
  rw [integral_indicator_const _ measurableSet_Ioc,
    Real.volume_real_Ioc_of_le (show x - a ≤ y - a by linarith), smul_eq_mul]
  ring

private lemma haar_shift_ordered {N : ℝ} (hn : 0 < N) (x y : ℝ) (hxy : x ≤ y) :
    (∫ u, |haar N u x - haar N u y|) ≤ 4 * Real.sqrt N * |x-y| := by
  let s := strip (Real.sqrt N) x y
  have hi (a : ℝ) : Integrable (s a) := strip_int _ _ _ a
  have hp (a u : ℝ) : 0 ≤ s a u := indicator_nonneg (fun _ _ => Real.sqrt_nonneg _) _
  let a := 1 / (2*N)
  let b := 1 / N
  have hd (u : ℝ) :
      |haar N u x - haar N u y| ≤ (s 0 u + s a u) + (s a u + s b u) := by
    have e : haar N u y - haar N u x = (s 0 u - s a u) - (s a u - s b u) := by
      rw [haar_steps hn, haar_steps hn]
      dsimp only [a, b, s]
      rw [← strip_steps hxy, ← strip_steps hxy, ← strip_steps hxy]
      ring
    rw [abs_sub_comm, e]
    have hi' (p q : ℝ) : |s p u - s q u| ≤ s p u + s q u :=
      (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (hp p u), abs_of_nonneg (hp q u)])
    exact (abs_sub _ _).trans (add_le_add (hi' 0 a) (hi' a b))
  have his (p q : ℝ) : Integrable (fun u => s p u + s q u) := (hi p).add (hi q)
  have hint : Integrable (fun u => (s 0 u + s a u) + (s a u + s b u)) :=
    (his 0 a).add (his a b)
  refine (integral_mono ((haar_int hn x).sub (haar_int hn y)).abs hint hd).trans_eq ?_
  rw [integral_add (his 0 a) (his a b),
    integral_add (hi 0) (hi a), integral_add (hi a) (hi b), abs_sub_comm,
    abs_of_nonneg (sub_nonneg.mpr hxy)]
  simp only [s, strip_area hxy]
  ring

theorem haar_shift_int {N : ℝ} (hn : 0 < N) (x y : ℝ) :
    (∫ u, |haar N u x - haar N u y|) ≤ 4 * Real.sqrt N * |x-y| := by
  rcases le_total x y with h | h
  · exact haar_shift_ordered hn x y h
  · simpa only [abs_sub_comm (haar N _ y) (haar N _ x), abs_sub_comm y x] using
      haar_shift_ordered hn y x h

end Gap.S
