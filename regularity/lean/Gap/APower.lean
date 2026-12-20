import Gap.Base
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Tactic.Linarith

/-! A finite power bound for extracting a restricted operator estimate. -/
noncomputable section
open scoped InnerProductSpace
namespace Gap

section General
variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

private lemma second_max {b : ℕ → ℝ} {C : ℝ}
    (hc : ∀ i, 2 * b (i+1) ≤ b i + b (i+2)) (h0 : b 0 ≤ C)
    (m : ℕ) (hm : b m ≤ C) (i : ℕ) (hi : i ≤ m) : b i ≤ C := by
  have slope (j : ℕ) : b j ≤ b 0 + (j : ℝ) * (b (j+1) - b j) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.cast_succ]
      have h : b (j+1) - b j ≤ b (j+2) - b (j+1) := by linarith [hc j]
      linarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) j)]
  induction m with
  | zero => simpa [Nat.eq_zero_of_le_zero hi] using h0
  | succ m ih =>
    rcases hi.eq_or_lt with e | l
    · exact e.symm ▸ hm
    · refine ih ?_ (Nat.le_of_lt_succ l)
      by_contra! h
      have hn := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) m)
        (sub_nonpos.mpr (hm.trans h.le))
      linarith [slope m]

variable {A : U →L[ℝ] U}

/-- Self-adjointness passes to each nonnegative integer power. -/
lemma power_swap (hs : ∀ x y, ⟪A x,y⟫_ℝ = ⟪x,A y⟫_ℝ)
    (i : ℕ) (x y : U) : ⟪(A^i) x,y⟫_ℝ = ⟪x,(A^i) y⟫_ℝ := by
  induction i generalizing x with
  | zero => simp
  | succ i ih =>
    conv_lhs => rw [pow_succ]
    rw [mul_apply_eq_comp, ih, hs, pow_succ', mul_apply_eq_comp]

/-- An even moment is the square norm of the middle power. -/
lemma power_half (hs : ∀ x y, ⟪A x,y⟫_ℝ = ⟪x,A y⟫_ℝ)
    (k : ℕ) (x : U) : ⟪x,(A^(2*k)) x⟫_ℝ = ‖(A^k) x‖^2 := by
  rw [two_mul, pow_add, mul_apply_eq_comp, ← power_swap hs, real_inner_self_eq_norm_sq]

/-- The two endpoint bounds control every intermediate power by convexity. -/
lemma power_max (hs : ∀ x y, ⟪A x,y⟫_ℝ = ⟪x,A y⟫_ℝ)
    (k : ℕ) (x : U) (i : ℕ) (hi : i ≤ 2*k) :
    ‖(A^i) x‖ ≤ ‖x + (A^(2*k)) x‖ := by
  have hn : 0 ≤ ⟪x,(A^(2*k)) x⟫_ℝ := (power_half hs k x).symm ▸ sq_nonneg _
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [norm_add_sq_real]
  refine second_max (b := fun n => ‖(A^n) x‖^2) ?_ ?_ (2*k) ?_ i hi
  · intro j
    have e : ⟪(A^j) x,(A^(j+2)) x⟫_ℝ = ‖(A^(j+1)) x‖^2 := by
      rw [pow_succ' A (j+1), mul_apply_eq_comp, ← hs,
        ← mul_apply_eq_comp, ← pow_succ', real_inner_self_eq_norm_sq]
    have hn' := sq_nonneg ‖(A^j) x - (A^(j+2)) x‖
    rw [norm_sub_sq_real, e] at hn'
    linarith only [hn']
  · simp only [pow_zero, one_apply_eq_self]
    linarith [sq_nonneg ‖(A^(2*k)) x‖]
  · linarith [sq_nonneg ‖x‖]

variable [CompleteSpace U]

/-- Testing against a vector plus an even power gives a dense set. -/
lemma power_dense (hs : ∀ x y, ⟪A x,y⟫_ℝ = ⟪x,A y⟫_ℝ)
    (k : ℕ) : DenseRange fun y => y + (A^(2*k)) y := by
  let R : U →L[ℝ] U := 1 + A^(2*k)
  have hr : R.rangeᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    have he : ⟪x + (A^(2*k)) x,x⟫_ℝ = 0 := hx (R x) ⟨x,rfl⟩
    rw [inner_add_left, real_inner_self_eq_norm_sq, real_inner_comm, power_half hs] at he
    exact norm_eq_zero.mp (by nlinarith [sq_nonneg ‖(A^k) x‖])
  change Dense (R.range : Set U)
  rw [Submodule.dense_iff_topologicalClosure_eq_top,
    ← Submodule.orthogonal_orthogonal_eq_closure, hr, Submodule.bot_orthogonal_eq_top]

/-- Convert a uniform scalar estimate on this range to a norm estimate. -/
lemma power_test (hs : ∀ x y, ⟪A x,y⟫_ℝ = ⟪x,A y⟫_ℝ)
    (k : ℕ) {u : U} {R : ℝ} (hR : 0 ≤ R)
    (h : ∀ y, |⟪u,y + (A^(2*k)) y⟫_ℝ| ≤ R * ‖y + (A^(2*k)) y‖) :
    ‖u‖ ≤ R := by
  have he : |⟪u,u⟫_ℝ| ≤ R * ‖u‖ := (power_dense hs k).induction_on
    (p := fun z => |⟪u,z⟫_ℝ| ≤ R * ‖z‖) u
    (isClosed_le (continuous_const.inner continuous_id).abs
      (continuous_const.mul continuous_norm)) h
  rw [real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _), sq] at he
  rcases (norm_nonneg u).eq_or_lt with h0|h0
  · rwa [← h0]
  · exact le_of_mul_le_mul_right he h0

end General
end Gap

