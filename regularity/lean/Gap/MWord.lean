import Gap.FWord
import Gap.MOpDefs

/-! # Even alternating words and powers of the averaged action -/
noncomputable section
namespace Gap

/-- The tail of an alternating word and its first two letters, in operator order. -/
private def peel (I : Type) (j : ℕ) :
    (Fin (2*(j+1)) → I) ≃ (Fin (2*j) → I) × (I × I) where
  toFun l := (fun i => l i.succ.succ, l 1, l 0)
  invFun q := Fin.cons (α := fun _ => I) q.2.2 (Fin.cons (α := fun _ => I) q.2.1 q.1)
  left_inv l := by
    funext i
    change Fin (2*j+2) at i
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      cases i using Fin.cases with
      | zero => rfl
      | succ i => simp only [Fin.cons_succ]
  right_inv q := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · funext i
      simp only [Fin.cons_succ]
    · rfl
    · rfl

variable {I : Type} [Fintype I] {M : I → Mat ℤ} {p : ℕ} {δ : ℝ}

theorem word_det_one (h : Letters p M δ) (j : ℕ) (l : Fin (2*j) → I) :
    ((word M (2*j) true l).normalize ((p:ℝ)^j)).det = 1 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h.prime.ne_zero
  rw [Mat.det_normalize, F.word_det h, Int.cast_pow, Int.cast_natCast, mul_comm 2 j,
    pow_mul, div_self (pow_ne_zero 2 (pow_ne_zero j hp))]

/-- The pullback action reverses multiplication, so the new right-hand
operator contributes the first pair of letters in the word. -/
theorem power_expansion (h : Letters p M δ) (j : ℕ) :
    (P p M)^j =
      meanOp (fun l : Fin (2*j) → I => V ((word M (2*j) true l).normalize ((p:ℝ)^j))) := by
  unfold P
  induction j with
  | zero => simp [meanOp, word, V_one]
  | succ j ih =>
    rw [pow_succ, ih, meanOp_mul, ← meanOp_equiv (peel I j)]
    apply congrArg meanOp
    funext l
    change V ((word M (2*j) true (fun i => l i.succ.succ)).normalize ((p:ℝ)^j)) *
      V (actor p M (l 1) (l 0)) = _
    rw [F.word_pair, pow_succ', Mat.normalize_mul,
      ← V_mul (actor_det h (l 1) (l 0)) (word_det_one h j _)]
    rfl

end Gap
