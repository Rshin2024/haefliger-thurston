import Gap.Targets
import Gap.RDivLocal
import Mathlib.NumberTheory.Divisors
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Fintype.BigOperators

/-! # A fixed-power estimate for the number of positive divisors

A divisor is determined by its exponents at the primes of the original
integer. The prime power estimate only charges an extra factor at a
prime below the fixed threshold. -/
noncomputable section
namespace Gap.R

/-- Inject divisors into the product of their possible exponent ranges. -/
private theorem divisor_count {a : ℕ} (ha : 0 < a) :
    a.divisors.card ≤ ∏ p ∈ a.primeFactors, (a.factorization p + 1) := by
  have nz (b : a.divisors) : b.val ≠ 0 := (Nat.pos_of_mem_divisors b.property).ne'
  have bound (b : a.divisors) (p : ℕ) : b.val.factorization p ≤ a.factorization p :=
    (Nat.factorization_le_iff_dvd (nz b) ha.ne').mpr (Nat.dvd_of_mem_divisors b.property) p
  let code : a.divisors → ∀ p : a.primeFactors, Fin (a.factorization p.val + 1) :=
    fun b p => ⟨b.val.factorization p.val, Nat.lt_succ_of_le (bound b p.val)⟩
  have inj : Function.Injective code := by
    intro b c e
    apply Subtype.ext
    apply Nat.eq_of_factorization_eq (nz b) (nz c)
    intro p
    by_cases hp : p ∈ a.primeFactors
    · exact congrArg Fin.val (congrFun e ⟨p, hp⟩)
    · have z : a.factorization p = 0 := Finsupp.notMem_support_iff.mp hp
      exact (Nat.eq_zero_of_le_zero ((bound b p).trans_eq z)).trans
        (Nat.eq_zero_of_le_zero ((bound c p).trans_eq z)).symm
  have h := Fintype.card_le_of_injective code inj
  rw [Fintype.card_coe, Fintype.card_pi] at h
  simp only [Fintype.card_fin] at h
  exact h.trans_eq (Finset.prod_coe_sort a.primeFactors (fun p => a.factorization p + 1))

private theorem small_prime_cost (m : ℕ) {C : ℝ} (hc : 1 ≤ C) (s : Finset ℕ) :
    (∏ p ∈ s, if p < 2^m then C else 1) ≤ C ^ (2^m : ℕ) := by
  rw [← Finset.prod_filter (fun p => p < 2^m) (fun _ => C), Finset.prod_const]
  apply pow_le_pow_right₀ hc
  have h : s.filter (fun p => p < 2^m) ⊆ Finset.range (2^m) :=
    fun _ hp => Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
  exact (Finset.card_le_card h).trans_eq (Finset.card_range _)

/-- For each fixed natural power, the divisor count raised to that power
is bounded by a constant times the original integer. -/
theorem divisor_power (m : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ a : ℕ, 0 < a → (a.divisors.card : ℝ) ^ m ≤ C * (a : ℝ) := by
  obtain ⟨C, hc, hp⟩ := prime_power m
  refine ⟨C ^ (2^m : ℕ), one_le_pow₀ hc, ?_⟩
  intro a ha
  have hc' : (a.divisors.card : ℝ) ≤
      ∏ p ∈ a.primeFactors, ((a.factorization p + 1 : ℕ) : ℝ) := by
    rw [← Nat.cast_prod]
    exact Nat.cast_le.mpr (divisor_count ha)
  have he : (∏ p ∈ a.primeFactors, (p : ℝ) ^ a.factorization p) = (a : ℝ) := by
    exact_mod_cast (Nat.prod_primeFactors_pow_factorization ha.ne').symm
  calc
    _ ≤ (∏ p ∈ a.primeFactors, ((a.factorization p + 1 : ℕ) : ℝ)) ^ m :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hc' _
    _ = ∏ p ∈ a.primeFactors, ((a.factorization p + 1 : ℕ) : ℝ) ^ m :=
      (Finset.prod_pow _ _ _).symm
    _ ≤ ∏ p ∈ a.primeFactors, (if p < 2^m then C else 1) * (p : ℝ) ^ a.factorization p :=
      Finset.prod_le_prod (fun _ _ => pow_nonneg (Nat.cast_nonneg _) _)
        (fun p h => hp p _ (Nat.prime_of_mem_primeFactors h).two_le)
    _ = (∏ p ∈ a.primeFactors, if p < 2^m then C else 1) * (a : ℝ) := by
      rw [Finset.prod_mul_distrib, he]
    _ ≤ _ := mul_le_mul_of_nonneg_right (small_prime_cost m hc _) (Nat.cast_nonneg _)

end Gap.R
