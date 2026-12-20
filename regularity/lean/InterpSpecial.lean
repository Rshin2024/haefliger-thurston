import InterpGrid
import Mathlib.Data.Matrix.Basic

/-!
# Specializing variables and multiplying separators

Vanishing after a single substitution gives divisibility by its linear
factor. Multiplying matrix witnesses once per occurrence of each factor
gives divisibility by the entire ordered grid product.
-/

noncomputable section
namespace HaefligerThurston.Interpolation
open MvPolynomial

variable {k J n : Type} [Field k]

section Substitution
variable [DecidableEq J]

/-- Replace one variable, leaving all other variables fixed. -/
def specialize (j : J) (w : MvPolynomial J k) : MvPolynomial J k →ₐ[k] MvPolynomial J k :=
  MvPolynomial.aeval (Function.update X j w)

/-- Substitution is the identity modulo the corresponding difference. -/
theorem dvd_sub_specialize (j : J) (w p : MvPolynomial J k) :
    X j - w ∣ p - specialize j w p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [specialize, MvPolynomial.algebraMap_eq]
  | add p q hp hq =>
    rw [map_add, add_sub_add_comm]
    exact dvd_add hp hq
  | mul_X p i hp =>
    have hx : X j - w ∣ X i - specialize j w (X i) := by
      rw [specialize, aeval_X]
      by_cases hi : i = j
      · rw [hi, Function.update_self]
      · rw [Function.update_of_ne hi, sub_self]
        exact dvd_zero _
    rw [map_mul, ← sub_add_sub_cancel (p * X i) (p * specialize j w (X i)),
      ← mul_sub, ← sub_mul]
    exact dvd_add (dvd_mul_of_dvd_right hx _) (dvd_mul_of_dvd_left hp _)

/-- The replacement polynomial may itself depend on the variable. -/
theorem dvd_of_specialize_eq_zero {j : J} {w p : MvPolynomial J k}
    (h : specialize j w p = 0) : X j - w ∣ p := by
  simpa only [h, sub_zero] using dvd_sub_specialize j w p

theorem X_dvd_of_specialize_zero {j : J} {p : MvPolynomial J k}
    (h : specialize j 0 p = 0) : X j ∣ p := by
  simpa only [sub_zero] using dvd_of_specialize_eq_zero h

theorem X_sub_one_dvd_of_specialize_one {j : J} {p : MvPolynomial J k}
    (h : specialize j 1 p = 0) : X j - 1 ∣ p :=
  dvd_of_specialize_eq_zero h

theorem X_sub_X_dvd_of_specialize_X {j i : J} {p : MvPolynomial J k}
    (h : specialize j (X i) p = 0) : X j - X i ∣ p :=
  dvd_of_specialize_eq_zero h

end Substitution

variable [Fintype n] [DecidableEq n]

/-- The subalgebra has a character-one witness divisible entrywise by `d`. -/
def HasSeparator (S : Subalgebra k (Matrix n n (MvPolynomial J k) × k))
    (d : MvPolynomial J k) : Prop :=
  ∃ U : Matrix n n (MvPolynomial J k), (U, 1) ∈ S ∧ ∀ r s, d ∣ U r s

namespace HasSeparator
variable {S : Subalgebra k (Matrix n n (MvPolynomial J k) × k)}

theorem one (S : Subalgebra k (Matrix n n (MvPolynomial J k) × k)) :
    HasSeparator S 1 :=
  ⟨1, S.one_mem, fun _ _ => one_dvd _⟩

theorem mul {a b : MvPolynomial J k} (ha : HasSeparator S a) (hb : HasSeparator S b) :
    HasSeparator S (a * b) := by
  obtain ⟨U, hU, hUa⟩ := ha
  obtain ⟨V, hV, hVb⟩ := hb
  refine ⟨U * V, ?_, ?_⟩
  · simpa only [Prod.mk_mul_mk, one_mul] using S.mul_mem hU hV
  · intro r s
    rw [Matrix.mul_apply]
    exact Finset.dvd_sum fun t _ => mul_dvd_mul (hUa r t) (hVb t s)

/-- Products concern the scalar factors. The matrix witnesses need not commute. -/
theorem prod {ι : Type} [Fintype ι] {f : ι → MvPolynomial J k}
    (h : ∀ i, HasSeparator S (f i)) : HasSeparator S (∏ i, f i) :=
  Finset.prod_induction f (HasSeparator S) (fun _ _ => mul) (one S) fun i _ => h i

theorem of_specialization [DecidableEq J] {j : J} {w : MvPolynomial J k}
    (h : ∃ U : Matrix n n (MvPolynomial J k), (U, 1) ∈ S ∧ U.map (specialize j w) = 0) :
    HasSeparator S (X j - w) := by
  obtain ⟨U, hU, hzero⟩ := h
  refine ⟨U, hU, fun r s => dvd_of_specialize_eq_zero ?_⟩
  exact congrArg (fun M : Matrix n n (MvPolynomial J k) => M r s) hzero

end HasSeparator

variable [Fintype J] [DecidableEq J]
    (S : Subalgebra k (Matrix n n (MvPolynomial J k) × k)) (L : ℕ)

/-- Multiply the witnesses with their full grid multiplicities. -/
theorem delta_separator
    (h0 : ∀ j : J, HasSeparator S (X j))
    (h1 : ∀ j : J, HasSeparator S (X j - 1))
    (hdiag : ∀ j i : J, j ≠ i → HasSeparator S (X j - X i)) :
    ∃ V : Matrix n n (MvPolynomial J k), (V, 1) ∈ S ∧ ∀ r s, delta k J L ∣ V r s := by
  change HasSeparator S (delta k J L)
  unfold delta gate cross
  apply HasSeparator.mul
  · exact HasSeparator.prod fun p => (h0 p.2).mul (h1 p.2)
  · apply HasSeparator.prod
    intro p
    apply HasSeparator.prod
    intro q
    by_cases h : p.2 = q.2
    · rw [ite_eq_left h]
      exact HasSeparator.one S
    · rw [ite_eq_right h]
      exact hdiag p.2 q.2 h

/-- Specialized witnesses from the three induction cases suffice. -/
theorem delta_separator_of_specializations
    (h0 : ∀ j : J, ∃ U : Matrix n n (MvPolynomial J k),
      (U, 1) ∈ S ∧ U.map (specialize j 0) = 0)
    (h1 : ∀ j : J, ∃ U : Matrix n n (MvPolynomial J k),
      (U, 1) ∈ S ∧ U.map (specialize j 1) = 0)
    (hdiag : ∀ j i : J, j ≠ i → ∃ U : Matrix n n (MvPolynomial J k),
      (U, 1) ∈ S ∧ U.map (specialize j (X i)) = 0) :
    ∃ V : Matrix n n (MvPolynomial J k), (V, 1) ∈ S ∧ ∀ r s, delta k J L ∣ V r s := by
  apply delta_separator S L
  · intro j
    simpa only [sub_zero] using HasSeparator.of_specialization (h0 j)
  · exact fun j => HasSeparator.of_specialization (h1 j)
  · exact fun j i h => HasSeparator.of_specialization (hdiag j i h)

end HaefligerThurston.Interpolation
