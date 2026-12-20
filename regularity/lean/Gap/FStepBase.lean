import Gap.Targets
import Gap.MBase
import Mathlib.Tactic.Linarith

/-! Integral matrix cancellation and separation of distinct letters. -/
namespace Gap.F

theorem step_scale_injective {q : ℤ} (hq : q ≠ 0) :
    Function.Injective (Mat.scale q : Mat ℤ → Mat ℤ) := by
  intro X Y h
  exact Mat.ext (mul_left_cancel₀ hq (congrArg Mat.a h))
    (mul_left_cancel₀ hq (congrArg Mat.b h))
    (mul_left_cancel₀ hq (congrArg Mat.c h))
    (mul_left_cancel₀ hq (congrArg Mat.d h))

private theorem int_small_zero {t : ℤ} {δ : ℝ}
    (h : |(t : ℝ)| ≤ δ) (hd : δ ≤ 1 / 10) : t = 0 := by
  obtain ⟨hl,hu⟩ := abs_le.mp h
  have h₁ : (-1 : ℝ) < t := by linarith
  have h₂ : (t : ℝ) < 1 := by linarith
  have l : (-1 : ℤ) < t := by exact_mod_cast h₁
  have u : t < 1 := by exact_mod_cast h₂
  omega

theorem step_near_scale {q : ℤ} (hq : q ≠ 0) {δ : ℝ} (hd : δ ≤ 1 / 10)
    {X : Mat ℤ} (h : ((Mat.scale q X).normalize q).Near δ) : X = 1 := by
  have hn : (q : ℝ) ≠ 0 := by exact_mod_cast hq
  simp only [Mat.Near, Mat.normalize_a, Mat.normalize_b, Mat.normalize_c, Mat.normalize_d,
    Mat.scale_a, Mat.scale_b, Mat.scale_c, Mat.scale_d, Int.cast_mul,
    mul_div_cancel_left₀ _ hn] at h
  refine Mat.ext ?_ (int_small_zero h.2.1 hd) (int_small_zero h.2.2.1 hd) ?_
  · change X.a = 1
    exact sub_eq_zero.mp (int_small_zero (t := X.a - 1) (by push_cast; exact h.1) hd)
  · change X.d = 1
    exact sub_eq_zero.mp (int_small_zero (t := X.d - 1) (by push_cast; exact h.2.2.2) hd)

theorem step_cancel_det {A X Y : Mat ℤ} (ha : A.det ≠ 0) (he : A * X = A * Y) :
    X = Y := by
  have hm := congrArg (A.adj * ·) he
  simp only [← mul_assoc, Mat.adj_mul, Mat.scale_mul, one_mul] at hm
  exact step_scale_injective ha hm

end Gap.F
