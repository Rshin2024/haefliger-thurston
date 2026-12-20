import Peak.QPulse
import Mathlib.Tactic.Ring

/-! Bounds for squared tensor differences through their coordinates. -/
noncomputable section
namespace Peak.Q

variable {d : Shape}

theorem sqdiff_bound (u v : Tensor d) {A B : ℝ}
    (hu : ∀ l, |u l| ≤ A) (hv : ∀ l, |v l| ≤ A)
    (hd : ∀ l, |u l - v l| ≤ B) :
    |sqdiff u v| ≤ (Fintype.card (Ind d) : ℝ) * ((A+A) * B) := by
  unfold sqdiff dot
  rw [Finset.mul_sum, ←Finset.sum_sub_distrib, ←Finset.sum_add_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : Ind d, (A+A)*B := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [show u j * u j - 2 * (u j * v j) + v j * v j =
        (u j - v j) * (u j - v j) by ring, abs_mul]
      have h : |u j - v j| ≤ A+A :=
        (abs_sub (u j) (v j)).trans (add_le_add (hu j) (hv j))
      exact mul_le_mul h (hd j) (abs_nonneg _) ((abs_nonneg _).trans h)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem pulse_mul_diff {u v a b A K D T R : ℝ}
    (hs : |u-v| ≤ D * T) (hv : |v| ≤ A) (ha : |a| ≤ K)
    (hb : |a-b| ≤ K * R) (hle : A ≤ D) :
    |u*a-v*b| ≤ (D*K)*(T+R) := by
  have hD : 0 ≤ D*T := (abs_nonneg _).trans hs
  have hv' := hv.trans hle
  calc
    _ = |(u-v)*a + v*(a-b)| := by ring_nf
    _ ≤ |(u-v)*a| + |v*(a-b)| := abs_add_le _ _
    _ = |u-v| * |a| + |v| * |a-b| := by rw [abs_mul,abs_mul]
    _ ≤ D*T*K + D*(K*R) := add_le_add
      (mul_le_mul hs ha (abs_nonneg _) hD)
      (mul_le_mul hv' hb (abs_nonneg _) ((abs_nonneg _).trans hv'))
    _ = _ := by ring

end Peak.Q

