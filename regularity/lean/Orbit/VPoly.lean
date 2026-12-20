import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.Linarith

/-! Finite powers of the residual of a rectangular Hilbert-space contraction. -/
noncomputable section
namespace HTOrbit.V
open ContinuousLinearMap

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

def rest (U : E →L[ℝ] F) : E →L[ℝ] E := 1 - (adjoint U).comp U

def iterate (U : E →L[ℝ] F) (k : ℕ) : E →L[ℝ] E := (rest U)^k

theorem rest_apply (U : E →L[ℝ] F) (x : E) :
    rest U x = x - adjoint U (U x) := rfl

theorem iterate_zero (U : E →L[ℝ] F) : iterate U 0 = 1 := pow_zero _

theorem iterate_zero_apply (U : E →L[ℝ] F) (x : E) : iterate U 0 x = x := by
  rw [iterate_zero]
  rfl

theorem iterate_succ_apply (U : E →L[ℝ] F) (k : ℕ) (x : E) :
    iterate U (k+1) x = rest U (iterate U k x) := by
  rw [iterate, pow_succ']
  rfl

theorem iterate_succ_apply_right (U : E →L[ℝ] F) (k : ℕ) (x : E) :
    iterate U (k+1) x = iterate U k (rest U x) := by
  rw [iterate, pow_succ]
  rfl

theorem rest_selfadjoint (U : E →L[ℝ] F) (x y : E) :
    inner ℝ (rest U x) y = inner ℝ x (rest U y) := by
  rw [rest_apply, rest_apply, inner_sub_left, inner_sub_right,
    adjoint_inner_left, adjoint_inner_right]

theorem iterate_selfadjoint (U : E →L[ℝ] F) (k : ℕ) (x y : E) :
    inner ℝ (iterate U k x) y = inner ℝ x (iterate U k y) := by
  induction k generalizing y with
  | zero => rw [iterate_zero_apply, iterate_zero_apply]
  | succ k ih =>
    rw [iterate_succ_apply, rest_selfadjoint, ih, iterate_succ_apply_right]

theorem adjoint_iterate (U : E →L[ℝ] F) (k : ℕ) :
    adjoint (iterate U k) = iterate U k :=
  (((iterate U k).eq_adjoint_iff (iterate U k)).mpr (iterate_selfadjoint U k)).symm

theorem rest_commute (U : E →L[ℝ] F) (x : E) :
    U (rest U x) = rest (adjoint U) (U x) := by
  rw [rest_apply, map_sub, rest_apply, adjoint_adjoint]

theorem iterate_commute (U : E →L[ℝ] F) (k : ℕ) (x : E) :
    U (iterate U k x) = iterate (adjoint U) k (U x) := by
  induction k with
  | zero => rw [iterate_zero_apply, iterate_zero_apply]
  | succ k ih => rw [iterate_succ_apply, rest_commute, ih, iterate_succ_apply]

variable {U : E →L[ℝ] F}

theorem adjoint_contract (hU : ‖U‖ ≤ 1) : ‖adjoint U‖ ≤ 1 := by
  simpa only [LinearIsometryEquiv.norm_map] using hU

theorem rest_inner (U : E →L[ℝ] F) (x : E) :
    inner ℝ (rest U x) x = ‖x‖ ^ 2 - ‖U x‖ ^ 2 := by
  rw [rest_apply, inner_sub_left, adjoint_inner_left, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq]

theorem rest_norm_sq (U : E →L[ℝ] F) (x : E) :
    ‖rest U x‖ ^ 2 = ‖x‖ ^ 2 - 2 * ‖U x‖ ^ 2 + ‖adjoint U (U x)‖ ^ 2 := by
  rw [rest_apply, norm_sub_sq_real, adjoint_inner_right, real_inner_self_eq_norm_sq]

theorem rest_loss (hU : ‖U‖ ≤ 1) (x : E) :
    ‖rest U x‖ ^ 2 + ‖U x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  have h : ‖adjoint U (U x)‖ ≤ ‖U x‖ := by
    simpa only [one_mul] using (adjoint U).le_of_opNorm_le (adjoint_contract hU) (U x)
  rw [rest_norm_sq]
  linarith only [pow_le_pow_left₀ (norm_nonneg _) h 2]

theorem rest_apply_le (hU : ‖U‖ ≤ 1) (x : E) :
    ‖rest U x‖ ≤ ‖x‖ := by
  nlinarith only [rest_loss hU x, sq_nonneg ‖U x‖, norm_nonneg (rest U x), norm_nonneg x]

theorem rest_contract (hU : ‖U‖ ≤ 1) : ‖rest U‖ ≤ 1 :=
  (rest U).opNorm_le_bound zero_le_one fun x => by rw [one_mul]; exact rest_apply_le hU x

theorem iterate_apply_le (hU : ‖U‖ ≤ 1) (k : ℕ) (x : E) :
    ‖iterate U k x‖ ≤ ‖x‖ := by
  induction k with
  | zero => rw [iterate_zero_apply]
  | succ k ih =>
    rw [iterate_succ_apply]
    exact (rest_apply_le hU _).trans ih

theorem iterate_contract (hU : ‖U‖ ≤ 1) (k : ℕ) :
    ‖iterate U k‖ ≤ 1 :=
  (iterate U k).opNorm_le_bound zero_le_one fun x => by
    rw [one_mul]
    exact iterate_apply_le hU k x

/-- The squared norm of a column is bounded by its diagonal entry. -/
theorem iterate_sq_le_inner (hU : ‖U‖ ≤ 1) (k : ℕ) (x : E) :
    ‖iterate U k x‖ ^ 2 ≤ inner ℝ (iterate U k x) x := by
  induction k using Nat.twoStepInduction generalizing x with
  | zero => rw [iterate_zero_apply, real_inner_self_eq_norm_sq]
  | one =>
    change ‖rest U x‖ ^ 2 ≤ inner ℝ (rest U x) x
    rw [rest_inner]
    linarith only [rest_loss hU x]
  | more k ih _ =>
    rw [iterate_succ_apply U (k+1), iterate_succ_apply_right U k, rest_selfadjoint]
    exact (pow_le_pow_left₀ (norm_nonneg _) (rest_apply_le hU _) 2).trans (ih _)

theorem iterate_nonneg (hU : ‖U‖ ≤ 1) (k : ℕ) (x : E) :
    0 ≤ inner ℝ (iterate U k x) x :=
  (sq_nonneg _).trans (iterate_sq_le_inner hU k x)

theorem sum_add_sq_le (hU : ‖U‖ ≤ 1) (k : ℕ) (x : E) :
    (∑ i ∈ Finset.range k, ‖U (iterate U i x)‖ ^ 2) + ‖iterate U k x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  induction k with
  | zero => simp only [Finset.range_zero, Finset.sum_empty, zero_add, iterate_zero_apply, le_refl]
  | succ k ih =>
    rw [Finset.sum_range_succ, iterate_succ_apply]
    linarith only [rest_loss hU (iterate U k x), ih]

theorem sum_le (hU : ‖U‖ ≤ 1) (k : ℕ) (x : E) :
    ∑ i ∈ Finset.range k, ‖U (iterate U i x)‖ ^ 2 ≤ ‖x‖ ^ 2 :=
  (le_add_of_nonneg_right (sq_nonneg _)).trans (sum_add_sq_le hU k x)

theorem trace_loss_sq (U : E →L[ℝ] F) (k : ℕ) (x : E) :
    ‖x‖ ^ 2 - ‖iterate U k x‖ ^ 2 ≤
      2 * ∑ i ∈ Finset.range k, ‖U (iterate U i x)‖ ^ 2 := by
  induction k with
  | zero => simp only [Finset.range_zero, Finset.sum_empty, mul_zero, iterate_zero_apply,
      sub_self, le_refl]
  | succ k ih =>
    rw [Finset.sum_range_succ, iterate_succ_apply, rest_norm_sq]
    linarith only [ih, sq_nonneg ‖adjoint U (U (iterate U k x))‖]

theorem trace_loss (hU : ‖U‖ ≤ 1) (k : ℕ) {x : E} (hx : ‖x‖ = 1) :
    1 - inner ℝ (iterate U k x) x ≤
      2 * ∑ i ∈ Finset.range k, ‖U (iterate U i x)‖ ^ 2 := by
  have h := (sub_le_sub_left (iterate_sq_le_inner hU k x) (‖x‖ ^ 2)).trans
    (trace_loss_sq U k x)
  rwa [hx, one_pow] at h

theorem iterate_image_antitone (hU : ‖U‖ ≤ 1) (x : E) :
    Antitone (fun k => ‖U (iterate U k x)‖ ^ 2) := by
  apply antitone_nat_of_succ_le
  intro k
  rw [iterate_succ_apply, rest_commute]
  exact pow_le_pow_left₀ (norm_nonneg _) (rest_apply_le (adjoint_contract hU) _) _

theorem decay (hU : ‖U‖ ≤ 1) (k : ℕ) (x : E) :
    ((k : ℝ)+1) * ‖U (iterate U k x)‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  have h : (∑ _i ∈ Finset.range (k+1), ‖U (iterate U k x)‖ ^ 2) ≤
      ∑ i ∈ Finset.range (k+1), ‖U (iterate U i x)‖ ^ 2 :=
    Finset.sum_le_sum fun _i hi =>
      iterate_image_antitone hU x (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    using h.trans (sum_le hU (k+1) x)

end HTOrbit.V
