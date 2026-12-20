import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
Deterministic Hilbert-space choice for the integral descent in Perfectness.tex (7).
At each step, only the old state is fixed. No independence hypothesis is needed.
-/

noncomputable section

namespace Critical.Average

open scoped InnerProductSpace

variable {ι H S : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Time-ordered products with state-dependent increments. -/
def play (step : ℕ → S → ι → S) (x₀ : S) : {n : ℕ} → (Fin n → ι) → S
  | 0, _ => x₀
  | n + 1, p => step n (play step x₀ (Fin.init p)) (p (Fin.last n))

@[simp] theorem play_zero (step : ℕ → S → ι → S) (x₀ : S) (p : Fin 0 → ι) :
    play step x₀ p = x₀ := rfl

@[simp] theorem play_snoc (step : ℕ → S → ι → S) (x₀ : S)
    {n : ℕ} (p : Fin n → ι) (i : ι) :
    play step x₀ (Fin.snoc p i : Fin (n+1) → ι) = step n (play step x₀ p) i := by
  rw [play, Fin.init_snoc, Fin.snoc_last]

variable [Fintype ι]

theorem norm_mean_le (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (z : ι → H) {a : ℝ} (hz : ∀ i, ‖z i‖ ≤ a) :
    ‖∑ i, w i • z i‖ ≤ a := by
  calc
    _ ≤ ∑ i, ‖w i • z i‖ := norm_sum_le _ _
    _ ≤ ∑ i, w i * a := Finset.sum_le_sum fun i _ => by
      rw [norm_smul, Real.norm_of_nonneg (hw i)]
      exact mul_le_mul_of_nonneg_left (hz i) (hw i)
    _ = a := by rw [← Finset.sum_mul, hw1, one_mul]

variable [Nonempty ι]

/-- The chosen increment has inner product with the old state no larger
than the inner product of the averaged increment. -/
theorem choose_inner (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (x : H) (z : ι → H) {b : ℝ} (hm : ‖∑ i, w i • z i‖ ≤ b) :
    ∃ i, ⟪x, z i⟫_ℝ ≤ ‖x‖ * b := by
  obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ
    (fun j => ⟪x, z j⟫_ℝ) Finset.univ_nonempty
  refine ⟨i, ?_⟩
  calc
    _ = ∑ j, w j * ⟪x, z i⟫_ℝ := by rw [← Finset.sum_mul, hw1, one_mul]
    _ ≤ ∑ j, w j * ⟪x, z j⟫_ℝ := Finset.sum_le_sum fun j hj =>
      mul_le_mul_of_nonneg_left (hi j hj) (hw j)
    _ = ⟪x, ∑ j, w j • z j⟫_ℝ := by rw [inner_sum]; simp only [real_inner_smul_right]
    _ ≤ ‖x‖ * ‖∑ j, w j • z j‖ := real_inner_le_norm _ _
    _ ≤ ‖x‖ * b := mul_le_mul_of_nonneg_left hm (norm_nonneg _)

/-- The square-root error accumulates with constant one. -/
theorem step_bound (x y : H) {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 ≤ t)
    (hx : ‖x‖ ≤ Real.sqrt t * a + t * b)
    (hy : ‖y‖ ≤ a) (hi : ⟪x, y⟫_ℝ ≤ ‖x‖ * b) :
    ‖x + y‖ ≤ Real.sqrt (t+1) * a + (t+1) * b := by
  have hs : Real.sqrt t ≤ Real.sqrt (t+1) := Real.sqrt_le_sqrt (by linarith)
  have hsq : ‖x + y‖ ^ 2 ≤ (Real.sqrt (t+1) * a + (t+1) * b) ^ 2 := by
    calc
      _ ≤ (‖x‖ + b)^2 + a^2 := by
        rw [norm_add_sq_real]
        nlinarith only [hi, pow_le_pow_left₀ (norm_nonneg _) hy 2, sq_nonneg b]
      _ ≤ (Real.sqrt t * a + t * b + b)^2 + a^2 :=
        add_le_add_left (pow_le_pow_left₀ (by positivity) (add_le_add_left hx b) 2) _
      _ = t*a^2 + 2*Real.sqrt t*a*((t+1)*b) + ((t+1)*b)^2 + a^2 := by
        linear_combination a^2 * Real.sq_sqrt ht
      _ ≤ t*a^2 + 2*Real.sqrt (t+1)*a*((t+1)*b) + ((t+1)*b)^2 + a^2 := by
        have h := mul_le_mul_of_nonneg_right hs (show 0 ≤ 2*a*((t+1)*b) by positivity)
        linarith only [h]
      _ = _ := by
        linear_combination -a^2 * Real.sq_sqrt (show 0 ≤ t+1 by positivity)
  exact le_of_sq_le_sq hsq (by positivity)

/-- The hypothesis is imposed on the actual displacements of the next states.
In particular the conditional means may depend on the entire prefix. -/
theorem greedy (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (step : ℕ → S → ι → S) (x₀ : S) (jet : S → H) (h₀ : jet x₀ = 0)
    (valid : ℕ → S → Prop) (hv : valid 0 x₀)
    {m : ℕ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (stable : ∀ j, j < m → ∀ y, valid j y → ∀ i, valid (j+1) (step j y i))
    (bound : ∀ j, j < m → ∀ y, valid j y → ∀ i, ‖jet (step j y i) - jet y‖ ≤ a)
    (mean : ∀ j, j < m → ∀ y, valid j y →
      ‖∑ i, w i • (jet (step j y i) - jet y)‖ ≤ b) :
    ∃ p : Fin m → ι, valid m (play step x₀ p) ∧
      ‖jet (play step x₀ p)‖ ≤ Real.sqrt m * a + m * b := by
  suffices ∀ n : ℕ, n ≤ m → ∃ p : Fin n → ι, valid n (play step x₀ p) ∧
      ‖jet (play step x₀ p)‖ ≤ Real.sqrt n * a + n * b from this m le_rfl
  intro n
  induction n with
  | zero =>
    intro _
    refine ⟨Fin.elim0, ?_, ?_⟩
    · exact hv
    · simp [h₀]
  | succ n ih =>
    intro hn
    obtain ⟨p, hp, hs⟩ := ih (Nat.le_of_succ_le hn)
    let y := play step x₀ p
    obtain ⟨i, hi⟩ := choose_inner w hw hw1 (jet y)
      (fun i => jet (step n y i) - jet y) (mean n hn y hp)
    refine ⟨Fin.snoc p i, ?_, ?_⟩
    · rw [play_snoc]
      exact stable n hn y hp i
    · rw [play_snoc, Nat.cast_succ]
      have h := step_bound _ _ ha hb (Nat.cast_nonneg n) hs (bound n hn y hp i) hi
      rw [add_comm (jet (play step x₀ p)), sub_add_cancel] at h
      exact h

end Critical.Average
