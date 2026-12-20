import FiniteCritical.CoverPolynomial
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! Symmetry of the finite-order real derivative and exact matching of the jet
of the Taylor polynomial at its center. -/

namespace Critical.Cover
open Equiv Set Metric MeasureTheory
open scoped ContDiff ENNReal

universe u

variable {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem swap_inj {α β : Type*} [DecidableEq α] [DecidableEq β]
    {h : α → β} (hh : Function.Injective h) (i j k : α) :
    Equiv.swap (h i) (h j) (h k) = h (Equiv.swap i j k) := by
  simp [Equiv.swap_apply_def, hh.eq_iff, apply_ite h]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] in
private theorem swap_middle {n : ℕ} (w : (Fin (n+1) → E) → F)
    (hf : ∀ v : Fin (n+1) → E, ∀ a b : Fin (n+1), a ≠ 0 → b ≠ 0 →
      w (v ∘ Equiv.swap a b) = w v)
    (hl : ∀ v : Fin (n+1) → E, ∀ a b : Fin (n+1), a ≠ Fin.last n → b ≠ Fin.last n →
      w (v ∘ Equiv.swap a b) = w v)
    (hn : 2 ≤ n) (v : Fin (n+1) → E) :
    w (v ∘ Equiv.swap 0 (Fin.last n)) = w v := by
  let z : Fin (n+1) := ⟨1, by omega⟩
  have h1 : z ≠ 0 := by simp [z]
  have h2 : z ≠ Fin.last n := by
    intro he
    have e := congrArg Fin.val he
    simp only [z, Fin.val_last] at e
    omega
  have h3 : (0 : Fin (n+1)) ≠ Fin.last n := by
    intro he
    have e := congrArg Fin.val he
    simp only [Fin.val_zero,Fin.val_last] at e
    omega
  rw [← Equiv.swap_mul_swap_mul_swap h2.symm h3.symm, Equiv.Perm.coe_mul,
    Equiv.Perm.coe_mul, ← Function.comp_assoc, ← Function.comp_assoc]
  rw [hl _ _ _ h2 h3, hf _ _ _ h3.symm h1, hl _ _ _ h2 h3]

/-- Swapping any two directions preserves the iterated derivative of a real
C^n map. The induction differentiates through the first direction, or recurs
on the derivative when keeping the last direction fixed. -/
theorem derivative_swap {n : ℕ} {f : E → F} (hf : ContDiff ℝ n f)
    (x : E) (v : Fin n → E) (a b : Fin n) :
    iteratedFDeriv ℝ n f x (v ∘ Equiv.swap a b) = iteratedFDeriv ℝ n f x v := by
  induction n generalizing F x with
  | zero => exact Fin.elim0 a
  | succ n ih =>
    have ht (v : Fin (n+1) → E) (a b : Fin (n+1)) (ha : a ≠ 0) (hb : b ≠ 0) :
        iteratedFDeriv ℝ (n+1) f x (v ∘ Equiv.swap a b) =
          iteratedFDeriv ℝ (n+1) f x v := by
      obtain ⟨i,rfl⟩ := Fin.eq_succ_of_ne_zero ha
      obtain ⟨j,rfl⟩ := Fin.eq_succ_of_ne_zero hb
      have e : Fin.tail (v ∘ Equiv.swap i.succ j.succ) =
          (Fin.tail v) ∘ Equiv.swap i j := by
        funext k
        simp [Fin.tail,swap_inj (Fin.succ_injective n)]
      have hd := hf.differentiable_iteratedFDeriv (m := n) (by exact_mod_cast Nat.lt_succ_self n) x
      have he : (fun y => iteratedFDeriv ℝ n f y ((Fin.tail v) ∘ Equiv.swap i j)) =
          (fun y => iteratedFDeriv ℝ n f y (Fin.tail v)) := by
        funext y
        exact ih (hf.of_le (by exact_mod_cast Nat.le_succ n)) y (Fin.tail v) i j
      rw [hd.iteratedFDeriv_succ_apply_left', hd.iteratedFDeriv_succ_apply_left', e, he,
        Function.comp_apply, Equiv.swap_apply_of_ne_of_ne ha.symm hb.symm]
    have hi (v : Fin (n+1) → E) (a b : Fin (n+1))
        (ha : a ≠ Fin.last n) (hb : b ≠ Fin.last n) :
        iteratedFDeriv ℝ (n+1) f x (v ∘ Equiv.swap a b) =
          iteratedFDeriv ℝ (n+1) f x v := by
      obtain ⟨i,rfl⟩ := Fin.eq_castSucc_of_ne_last ha
      obtain ⟨j,rfl⟩ := Fin.eq_castSucc_of_ne_last hb
      have e : Fin.init (v ∘ Equiv.swap i.castSucc j.castSucc) =
          (Fin.init v) ∘ Equiv.swap i j := by
        funext k
        simp [Fin.init,swap_inj (Fin.castSucc_injective n)]
      have hd : ContDiff ℝ n (fderiv ℝ f) := hf.fderiv_right (by simp)
      rw [iteratedFDeriv_succ_apply_right, iteratedFDeriv_succ_apply_right, e,
        Function.comp_apply, Equiv.swap_apply_of_ne_of_ne ha.symm hb.symm]
      exact congrArg (fun T : E →L[ℝ] F => T (v (Fin.last n))) (ih hd x (Fin.init v) i j)
    have hcross : iteratedFDeriv ℝ (n+1) f x (v ∘ Equiv.swap 0 (Fin.last n)) =
        iteratedFDeriv ℝ (n+1) f x v := by
      by_cases h : 2 ≤ n
      · exact swap_middle _ ht hi h v
      interval_cases n
      · simp
      · have hs := hf.contDiffAt (x := x) |>.isSymmSndFDerivAt (by simp)
        rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply, Function.comp_apply,
          Function.comp_apply, Equiv.swap_apply_left]
        have e : (1 : Fin 2) = Fin.last 1 := rfl
        rw [e, Equiv.swap_apply_right]
        exact hs _ _
    by_cases ha : a = 0
    · subst a
      by_cases hb : b = Fin.last n
      · subst b; exact hcross
      by_cases h : (0 : Fin (n+1)) = Fin.last n
      · have he := congrArg Fin.val h
        simp only [Fin.val_zero,Fin.val_last] at he
        subst n
        exact (hb (by ext; simp)).elim
      exact hi v _ _ h hb
    by_cases hb : b = 0
    · subst b
      rw [Equiv.swap_comm]
      by_cases h : a = Fin.last n
      · subst a; exact hcross
      by_cases e : (0 : Fin (n+1)) = Fin.last n
      · have he := congrArg Fin.val e
        simp only [Fin.val_zero,Fin.val_last] at he
        subst n
        exact (h (by ext; simp)).elim
      exact hi v _ _ e h
    exact ht v a b ha hb


theorem derivative_perm {n : ℕ} {f : E → F} (hf : ContDiff ℝ n f)
    (x : E) (v : Fin n → E) (σ : Equiv.Perm (Fin n)) :
    iteratedFDeriv ℝ n f x (v ∘ σ) = iteratedFDeriv ℝ n f x v := by
  induction σ using Equiv.Perm.swap_induction_on' with
  | one => rfl
  | mul_swap σ i j _ ih =>
    rw [Equiv.Perm.coe_mul, ← Function.comp_assoc, derivative_swap hf x, ih]

/-- The full finite jet of the Taylor polynomial at its base point agrees
with the jet of f, with no analyticity assumption on f. -/
theorem polynomial_matches [CompleteSpace F] {r : ℕ} {f : E → F}
    (hf : ContDiff ℝ r f) (x : E) (i : ℕ) (hi : i ≤ r) :
    iteratedFDeriv ℝ i (polynomial f (r+1) x) x = iteratedFDeriv ℝ i f x := by
  have h := polynomial_at_center f (r+1) x
  have hf' : ContDiff ℝ i f := hf.of_le (by exact_mod_cast hi)
  ext v
  rw [h.toHasFPowerSeriesOnBall.iteratedFDeriv_eq_sum_of_completeSpace v]
  have he (σ : Equiv.Perm (Fin i)) :
      coefficients f (r+1) x i (fun j => v (σ j)) =
        ((i.factorial : ℝ)⁻¹) • (iteratedFDeriv ℝ i f x v) := by
    unfold coefficients
    rw [ite_eq_left (Nat.lt_succ_of_le hi), smul_apply]
    exact congrArg (fun z : F => ((i.factorial : ℝ)⁻¹) • z) (derivative_perm hf' x v σ)
  have hpos : 0 < (i.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos i)
  simp only [he,Finset.sum_const,Finset.card_univ,Fintype.card_perm,Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]

end Critical.Cover
