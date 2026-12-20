import Gap.SBase
import Gap.SHaarBase

/-! Support and pointwise bounds for the translated Haar kernel. -/
namespace Gap.S

private theorem ker_cut_bound (u : ℝ) : |cut u| ≤ 1 := by
  have hn : 0 ≤ cut u := le_max_left _ _
  rw [abs_of_nonneg hn]
  exact max_le zero_le_one (min_le_left _ _)

private theorem ker_cut_support {u : ℝ} (hu : cut u ≠ 0) : |u| ≤ 5 := by
  by_contra! h
  exact hu (max_eq_left ((min_le_right _ _).trans (sub_nonpos.mpr h.le)))

theorem ker_support {N X x u : ℝ} {A : Mat ℝ} (hn : 1 ≤ N) (hX : 1 ≤ X)
    (hd : A.det = 1) (hb : A.Bound X) (hs : ker N A x u ≠ 0) :
    x ∈ region A N X ∧ |u| ≤ 5 ∧ |A.den x|⁻¹ ≤ 7*X := by
  have hN : 0 < N := zero_lt_one.trans_le hn
  have hX0 : 0 ≤ X := zero_le_one.trans hX
  have hc : cut u ≠ 0 := fun e => hs (by simp [ker, e])
  have hx : haar N u x ≠ 0 := fun e => hs (by simp [ker, e])
  have hy : haar N u (A.mob x) ≠ 0 := fun e => hs (by simp [ker, e])
  have hd0 : A.den x ≠ 0 := fun e => hs (by simp [ker, e])
  have hu := ker_cut_support hc
  obtain ⟨hu₁,hu₂⟩ := abs_le.mp hu
  obtain ⟨hx₁,hx₂⟩ := haar_interval hN hx
  obtain ⟨hy₁,hy₂⟩ := haar_interval hN hy
  have hone : 1 / N ≤ 1 := (div_le_one hN).mpr hn
  have hx6 : |x| ≤ 6 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hy6 : |A.mob x| ≤ 6 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hsub : |A.mob x - x| ≤ 1/N := abs_le.mpr ⟨by linarith, by linarith⟩
  have hm : A.mob x * A.den x = A.a*x + A.b := div_mul_cancel₀ _ hd0
  have hden : |A.den x| ≤ 7*X := by
    calc
      _ ≤ |A.c*x| + |A.d| := abs_add_le _ _
      _ ≤ X*6 + X := by
        rw [abs_mul]
        exact add_le_add (mul_le_mul hb.2.2.1 hx6 (abs_nonneg _) hX0) hb.2.2.2
      _ = _ := by ring
  have hq : quad A x = (A.mob x - x) * A.den x := by
    rw [sub_mul, hm]
    unfold quad Mat.den
    ring
  have hi : (A.den x)⁻¹ = A.a - A.c * A.mob x := by
    rw [← one_div, div_eq_iff hd0, sub_mul, mul_assoc, hm]
    calc
      1 = A.det := hd.symm
      _ = _ := by unfold Mat.det Mat.den; ring
  refine ⟨⟨hx6, ?_⟩, hu, ?_⟩
  · rw [hq, abs_mul]
    exact (mul_le_mul hsub hden (abs_nonneg _) (by positivity)).trans_eq (by ring)
  · rw [← abs_inv, hi]
    calc
      _ ≤ |A.a| + |A.c * A.mob x| := abs_sub _ _
      _ ≤ X + X*6 := by
        rw [abs_mul]
        exact add_le_add hb.1 (mul_le_mul hb.2.2.1 hy6 (abs_nonneg _) hX0)
      _ = _ := by ring

theorem ker_dom {N X : ℝ} {A : Mat ℝ} (hn : 1 ≤ N) (hX : 1 ≤ X)
    (hd : A.det = 1) (hb : A.Bound X) (x u : ℝ) :
    |ker N A x u| ≤ 7*X*Real.sqrt N * |haar N u x| := by
  have hX0 : 0 ≤ X := zero_le_one.trans hX
  by_cases hs : ker N A x u = 0
  · rw [hs, abs_zero]
    positivity
  have hi := (ker_support hn hX hd hb hs).2.2
  rw [ker, abs_mul, abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ |A.den x|⁻¹ by positivity)]
  calc
    _ ≤ |A.den x|⁻¹ * |haar N u (A.mob x)| * |haar N u x| :=
      mul_le_of_le_one_left (by positivity) (ker_cut_bound u)
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul hi (haar_bound N u (A.mob x)) (abs_nonneg _) (by positivity)) (abs_nonneg _)

theorem ker_bound {N X : ℝ} {A : Mat ℝ} (hn : 1 ≤ N) (hX : 1 ≤ X)
    (hd : A.det = 1) (hb : A.Bound X) (x u : ℝ) :
    |ker N A x u| ≤ 7*X*N := by
  have hX0 : 0 ≤ X := zero_le_one.trans hX
  refine (ker_dom hn hX hd hb x u).trans ?_
  calc
    _ ≤ 7*X*Real.sqrt N * Real.sqrt N :=
      mul_le_mul_of_nonneg_left (haar_bound N u x) (by positivity)
    _ = _ := by rw [mul_assoc, Real.mul_self_sqrt (zero_le_one.trans hn)]

end Gap.S
