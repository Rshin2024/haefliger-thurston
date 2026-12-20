import Disproof.PSwap

/-! Conditional averages over a finite set of coordinates.
The ambient product is kept fixed, so independence follows from a coordinate swap. -/
noncomputable section
namespace HTNegative.P

variable {I Ω : Type} [Fintype I] [DecidableEq I] [Fintype Ω] [Nonempty Ω]

theorem avg_switch {A B : Type} [Fintype A] [Fintype B] (f : A → B → ℝ) :
    avg (fun x => avg (f x)) = avg (fun y => avg (fun x => f x y)) := by
  unfold avg
  rw [← Finset.sum_div, ← Finset.sum_div, Finset.sum_comm]
  exact div_right_comm _ _ _

theorem avg_mono {A : Type} [Fintype A] {f g : A → ℝ} (h : ∀ a, f a ≤ g a) :
    avg f ≤ avg g := by
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum (fun a _ => h a)) (by positivity)

theorem avg_mul {A : Type} [Fintype A] (c : ℝ) (f : A → ℝ) :
    avg (fun a => c * f a) = c * avg f := by
  rw [avg, avg, ← Finset.mul_sum, mul_div_assoc]

theorem avg_fixed {A : Type} [Fintype A] [Nonempty A] (c : ℝ) :
    avg (fun _ : A => c) = c := by
  have hp : (Fintype.card A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [avg, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ hp]

theorem avg_dist {A : Type} [Fintype A] [Nonempty A] (f g : A → ℝ) (d : ℝ)
    (h : ∀ a, |f a - g a| ≤ d) : |avg f - avg g| ≤ d := by
  have hp : 0 < (Fintype.card A : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [avg, avg, ← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos hp, div_le_iff₀ hp]
  calc
    _ ≤ ∑ a, |f a - g a| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : A, d := Finset.sum_le_sum fun a _ => h a
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

def cond (s : Finset I) (f : (I → Ω) → ℝ) (x : I → Ω) : ℝ :=
  avg (fun y : I → Ω => f (fun j => if j ∈ s then y j else x j))

theorem cond_empty (f : (I → Ω) → ℝ) (x : I → Ω) :
    cond ∅ f x = f x := by
  simp only [cond, Finset.notMem_empty, ite_false, avg_fixed]

omit [Nonempty Ω] in
theorem cond_univ (f : (I → Ω) → ℝ) (x : I → Ω) :
    cond Finset.univ f x = avg f := by
  simp only [cond, Finset.mem_univ, ite_true]

theorem cond_insert (s : Finset I) (i : I) (hi : i ∉ s)
    (f : (I → Ω) → ℝ) (x : I → Ω) :
    cond (insert i s) f x = avg (fun a => cond s f (Function.update x i a)) := by
  unfold cond
  rw [← avg_refresh (fun y : I → Ω =>
    f (fun j => if j ∈ insert i s then y j else x j)) i, avg_switch]
  congr 1
  funext a
  congr 1
  funext y
  congr 1
  funext j
  by_cases hji : j = i
  · subst j
    simp [hi]
  · simp [hji]

theorem cond_osc (s : Finset I) (f : (I → Ω) → ℝ) (d : ℝ)
    (h : ∀ a b i, (∀ j, j ≠ i → a j = b j) → |f a - f b| ≤ d)
    (x : I → Ω) (i : I) (a b : Ω) :
    |cond s f (Function.update x i a) - cond s f (Function.update x i b)| ≤ d := by
  apply avg_dist
  intro y
  apply h _ _ i
  intro j hji
  simp only [Function.update_of_ne hji]

end HTNegative.P
