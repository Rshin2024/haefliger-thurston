import Gap.Targets
import Gap.MBase
import Mathlib.Tactic.Linarith

/-! Determinants and entrywise growth of alternating words. -/
namespace Gap.F

variable {I : Type}

/-- An even word starting with an adjugate returns to the same starting
convention after the first pair. -/
theorem word_pair (M : I → Mat ℤ) (j : ℕ) (l : Fin (2*(j+1)) → I) :
    word M (2*(j+1)) true l =
      ((M (l 0)).adj * M (l 1)) * word M (2*j) true (fun i => l i.succ.succ) := by
  change (M (l 0)).adj * (M (l (0 : Fin (2*j+1)).succ) *
    word M (2*j) true (fun i => l i.succ.succ)) = _
  rw [← mul_assoc, Fin.succ_zero_eq_one]

variable [Fintype I] {p : ℕ} {M : I → Mat ℤ} {δ : ℝ}

theorem word_det (h : Letters p M δ) (k : ℕ) (s : Bool) (l : Fin k → I) :
    (word M k s l).det = (p : ℤ)^k := by
  induction k generalizing s with
  | zero => rw [word, Mat.det_one, pow_zero]
  | succ k ih =>
    rw [word, Mat.det_mul, ih, pow_succ']
    split <;> simp [h.det]

private theorem near_two {A : Mat ℝ} (ha : A.Near δ) (hd : δ ≤ 1/10) :
    A.Bound 2 := by
  have diag {x : ℝ} (hx : |x - 1| ≤ δ) : |x| ≤ 2 := by
    obtain ⟨lo, hi⟩ := abs_le.mp hx
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hδ : δ ≤ 2 := by linarith
  exact ⟨diag ha.1, ha.2.1.trans hδ, ha.2.2.1.trans hδ, diag ha.2.2.2⟩

private theorem bound_product {A B : Mat ℝ} {X : ℝ}
    (ha : A.Bound 2) (hb : B.Bound X) : (A * B).Bound (4 * X) := by
  have entry {a b c d : ℝ} (h₁ : |a| ≤ 2) (h₂ : |b| ≤ X)
      (h₃ : |c| ≤ 2) (h₄ : |d| ≤ X) : |a*b+c*d| ≤ 4*X := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, show (4:ℝ)*X = 2*X+2*X by ring]
    exact add_le_add (mul_le_mul h₁ h₂ (abs_nonneg _) (by norm_num))
      (mul_le_mul h₃ h₄ (abs_nonneg _) (by norm_num))
  obtain ⟨a,b,c,d⟩ := ha
  obtain ⟨e,f,g,h⟩ := hb
  exact ⟨entry a e b g, entry a f b h, entry c e d g, entry c f d h⟩

/-- Each pair has determinant p² and is within δ of the identity after
division by p. Left multiplication then costs at most a factor of four. -/
theorem word_bound (h : Letters p M δ) (hd : δ ≤ 1/10) (j : ℕ)
    (l : Fin (2*j) → I) :
    ((word M (2*j) true l).normalize ((p:ℝ)^j)).Bound (4^j) := by
  induction j with
  | zero => simp [word, Mat.Bound]
  | succ j ih =>
    rw [word_pair, pow_succ', Mat.normalize_mul, pow_succ']
    exact bound_product (near_two (h.left _ _) hd) (ih _)

end Gap.F
