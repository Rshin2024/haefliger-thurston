import EvaluationExp
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Interpolation on Euclidean space for arbitrary mixed partial words

This proof uses no functional-analytic interpolation theorem. A one-step
finite difference estimate shortens the common envelope of all intermediate
orders by a factor two. Iteration starts from the given finite high norm.
-/
noncomputable section
namespace HaefligerThurston.Evaluation
open Smooth Set

variable {ι : Type} [Fintype ι] [DecidableEq ι] {f : Fun ι} {A B H : ℝ}

lemma ray_derivative (f : Fun ι) (x : Space ι) (i : ι) (δ s : ℝ) :
    HasDerivAt (fun t => value (x+(t*δ) • unit i) f)
      (δ * value (x+(s*δ) • unit i) (d i f)) s := by
  have hd : HasDerivAt (fun t => x+(t*δ) • unit i) (δ • unit i) s := by
    simpa only [one_mul] using ((((hasDerivAt_id' s).mul_const δ).smul_const (unit i)).const_add x)
  apply ((diff f _).hasFDerivAt.comp_hasDerivAt s hd).congr_deriv
  rw [map_smul]; rfl

lemma first_step {δ : ℝ} (hδ : 0 ≤ δ) (i : ι) (hf : ∀ x, |value x f| ≤ A)
    (hg : ∀ x, |value x (d i (d i f))| ≤ B) (x : Space ι) :
    δ * |value x (d i f)| ≤ 2*A + δ^2 * B := by
  let g := fun k (s : ℝ) => value (x+(s*δ) • unit i) ((d i)^[k] f)
  have hd (k : ℕ) (s : ℝ) (_ : s ∈ Icc (0:ℝ) 1) :
      HasDerivAt (g k) (-(-δ) * g (k+1) s) s := by
    unfold g
    rw [neg_neg, Function.iterate_succ_apply']
    exact ray_derivative _ _ _ _ _
  have he := time_remainder g hd 2 (fun _ _ => hg _) 1 ⟨zero_le_one, le_rfl⟩
  have hv : g 1 0 = value x (d i f) := by simp [g]
  have hw : g 0 0 = value x f := by simp [g]
  have hq : approx (-δ) (fun k => g k 0) 2 1 = value x f + δ * value x (d i f) := by
    rw [approx, Finset.sum_range_succ, Finset.sum_range_succ]
    simp [hv,hw]
  rw [hq, abs_neg, abs_of_nonneg hδ] at he
  have hf' : |g 0 1| ≤ A := hf _
  have h1 := abs_le.mp hf'
  have h2 := abs_le.mp (hf x)
  have h3 := abs_le.mp he
  rw [← abs_of_nonneg hδ, ←abs_mul, abs_of_nonneg hδ]
  exact abs_le.mpr (by constructor <;> linarith)

lemma halve {C P Q R : ℝ} (hC : 0 ≤ C) (hP : 0 < P) (hQ : 0 < Q)
    (hq : Q^2 = 64*P*R) (i : ι) (hf : ∀ x, |value x f| ≤ (2*C)*P)
    (hg : ∀ x, |value x (d i (d i f))| ≤ (2*C)*R) (x : Space ι) :
    |value x (d i f)| ≤ C*Q := by
  let δ := 8*P/Q
  have hd : 0 < δ := by unfold δ; positivity
  have he := first_step hd.le i hf hg x
  have e1 : δ * Q = 8*P := div_mul_cancel₀ _ hQ.ne'
  have e2 : δ^2 * R = P := by
    unfold δ
    field_simp
    rw [hq]
    ring
  apply le_of_mul_le_mul_left _ hd
  apply he.trans
  calc
    _ = 6*C*P := by linear_combination 2*C*e2
    _ ≤ 8*C*P := by nlinarith [mul_nonneg hC hP.le]
    _ = δ*(C*Q) := by linear_combination -C*e1

def allowance (H : ℝ) (h k : ℕ) := 8^(k*(h-k)) * H^k

lemma allowance_one (hH : 1 ≤ H) (h k : ℕ) : 1 ≤ allowance H h k :=
  one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ hH)

lemma allowance_mid {h k : ℕ} (hk : k+2 ≤ h) (H : ℝ) :
    allowance H h (k+1)^2 = 64 * allowance H h k * allowance H h (k+2) := by
  have e : (k+1)*(h-(k+1))*2 = 2+k*(h-k)+(k+2)*(h-(k+2)) := by
    rw [show h-(k+1) = h-(k+2)+1 by omega, show h-k = h-(k+2)+2 by omega]
    ring
  rw [allowance, allowance, allowance, mul_pow, ←pow_mul, ←pow_mul, e,
      show (k+1)*2 = k+(k+2) by omega, pow_add, pow_add, pow_add]
  ring

lemma extra_halve {h : ℕ} (hH : 1 ≤ H) (hB : 1 ≤ B)
    (h₀ : ∀ x, |value x f| ≤ 1) (h₁ : All 1 h 0 (H^h) f)
    (he : ∀ l : List ι, l.length ≤ h → ∀ x,
      |jet f x l| ≤ 2*B * allowance H h l.length) :
    ∀ l : List ι, l.length ≤ h → ∀ x, |jet f x l| ≤ B * allowance H h l.length := by
  intro l hl x
  cases l with
  | nil =>
    exact (h₀ x).trans (one_le_mul_of_one_le_of_one_le hB (allowance_one hH _ _))
  | cons i l =>
    by_cases h : (i::l).length = h
    · have ht := h₁ x (i::l) hl
      rw [one_pow, mul_one] at ht
      rw [h, allowance, Nat.sub_self, mul_zero, pow_zero, one_mul]
      exact ht.trans (le_mul_of_one_le_left (zero_le_one.trans (one_le_pow₀ hH)) hB)
    · have hl' : l.length+2 ≤ _ := Nat.lt_of_le_of_ne hl h
      exact halve (zero_le_one.trans hB)
        (zero_lt_one.trans_le (allowance_one hH _ l.length))
        (zero_lt_one.trans_le (allowance_one hH _ (l.length+1)))
        (allowance_mid hl' H) i (fun y => he l (by simp at hl;omega) y)
        (fun y => he (i::i::l) hl' y) x

/-- Uniform mixed derivatives with the sharp exponent of the high norm.
H^h is an upper bound for all derivatives through h. -/
theorem interpolate {h : ℕ} (hH : 1 ≤ H) (h₀ : ∀ x, |value x f| ≤ 1)
    (h₁ : All 1 h 0 (H^h) f) :
    All H h 0 (8^(h*h)) f := by
  let Q := fun n : ℕ => ∀ l : List ι, l.length ≤ h → ∀ x,
    |jet f x l| ≤ 2^n * allowance H h l.length
  have down (n : ℕ) (hn : Q (n+1)) : Q n := by
    apply extra_halve hH (one_le_pow₀ (by norm_num)) h₀ h₁
    simpa only [Q,pow_succ'] using hn
  obtain ⟨n,_,hn⟩ := exists_nat_pow_near (one_le_pow₀ hH (n:=h)) (by norm_num : (1:ℝ) < 2)
  have start : Q (n+1) := by
    intro l hl x
    have hh := h₁ x l hl
    rw [one_pow, mul_one] at hh
    exact hh.trans (hn.le.trans (le_mul_of_one_le_right (by positivity) (allowance_one hH _ _)))
  have finish : ∀ n, Q n → Q 0 := by
    intro k
    induction k with
    | zero => exact id
    | succ k ih => exact fun h => ih (down k h)
  intro x l hl
  have hb := finish _ start l hl x
  rw [pow_zero, one_mul, allowance] at hb
  rw [Nat.sub_zero]
  exact hb.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul hl (Nat.sub_le _ _)))
    (zero_le_one.trans (one_le_pow₀ hH)))
end HaefligerThurston.Evaluation
