import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.FinRange

/-!
# Extending distinguished words to a common positive length

Multiplication in the target algebra may be noncommutative. A distinguished
letter can be replaced by a linear combination of pairs, with a distinguished
letter in each pair. This increases word length while preserving the option
to repeat the operation.
-/

namespace HaefligerThurston.Interpolation
variable {k κ A : Type} [Field k] [Ring A] [Algebra k A]

/-- Products of arbitrary words containing at least one letter of I. -/
def distinguishedWordProducts (LLetters : κ → A) (I : Set κ) : Set A :=
  {a | ∃ w : List κ, (∃ x ∈ w, x ∈ I) ∧ (w.map LLetters).prod = a}

/-- Products of length L containing at least one letter of I. -/
def distinguishedProductsAt (LLetters : κ → A) (I : Set κ) (L : ℕ) : Set A :=
  {a | ∃ w : List κ, w.length = L ∧ (∃ x ∈ w, x ∈ I) ∧ (w.map LLetters).prod = a}

/-- Two-letter products where either position may witness membership in I. -/
def distinguishedPairs (LLetters : κ → A) (I : Set κ) : Set A :=
  {a | ∃ x y : κ, (x ∈ I ∨ y ∈ I) ∧ LLetters x * LLetters y = a}

/-- Extending a word at one distinguished letter increases length by one. -/
theorem distinguished_span_mono
    (LLetters : κ → A) (I : Set κ)
    (h₂ : ∀ x ∈ I, LLetters x ∈ Submodule.span k (distinguishedPairs LLetters I)) :
    Monotone (fun L => Submodule.span k (distinguishedProductsAt LLetters I L)) := by
  apply monotone_nat_of_le_succ
  intro L
  apply Submodule.span_le.mpr
  rintro _ ⟨w, hlen, ⟨x, hx, hI⟩, rfl⟩
  obtain ⟨u, v, rfl⟩ := List.append_of_mem hx
  simp only [List.map_append, List.prod_append, List.map_cons, List.prod_cons]
  have hp := h₂ x hI
  generalize LLetters x = b at hp ⊢
  induction hp using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨y, z, hyz, rfl⟩ := ha
    apply Submodule.subset_span
    refine ⟨u ++ y :: z :: v, ?_, ?_, ?_⟩
    · simp only [List.length_append, List.length_cons] at hlen ⊢
      rw [← hlen]
      simp only [Nat.add_assoc]
    · rcases hyz with hy | hz
      · exact ⟨y, List.mem_append_right _ (by simp), hy⟩
      · exact ⟨z, List.mem_append_right _ (by simp), hz⟩
    · simp only [List.map_append, List.map_cons, List.prod_append, List.prod_cons, mul_assoc]
  | zero =>
    rw [zero_mul, mul_zero]
    exact Submodule.zero_mem _
  | add a b _ _ ha hb =>
    rw [add_mul, mul_add]
    exact Submodule.add_mem _ ha hb
  | smul c a _ ha =>
    rw [smul_mul_assoc, mul_smul_comm]
    exact Submodule.smul_mem _ _ ha

/-- Every element of the full distinguished span is represented at every
sufficiently large fixed length. -/
theorem eventually_mem_distinguished_span
    (LLetters : κ → A) (I : Set κ)
    (h₂ : ∀ x ∈ I, LLetters x ∈ Submodule.span k (distinguishedPairs LLetters I))
    {a : A} (ha : a ∈ Submodule.span k (distinguishedWordProducts LLetters I)) :
    ∃ N : ℕ, ∀ L ≥ N, a ∈ Submodule.span k (distinguishedProductsAt LLetters I L) := by
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨w, hw, rfl⟩ := ha
    refine ⟨w.length, fun L hL => distinguished_span_mono LLetters I h₂ hL ?_⟩
    exact Submodule.subset_span ⟨w, rfl, hw, rfl⟩
  | zero => exact ⟨0, fun _ _ => Submodule.zero_mem _⟩
  | add a b _ _ ha hb =>
    obtain ⟨M, hM⟩ := ha
    obtain ⟨N, hN⟩ := hb
    refine ⟨max M N, fun L hL => Submodule.add_mem _ ?_ ?_⟩
    · exact hM L ((le_max_left M N).trans hL)
    · exact hN L ((le_max_right M N).trans hL)
  | smul c a _ ha =>
    obtain ⟨M, hM⟩ := ha
    exact ⟨M, fun L hL => Submodule.smul_mem _ c (hM L hL)⟩

/-- Forget the distinguished position and enumerate the letters in order. -/
theorem distinguishedProductsAt_subset_range (LLetters : κ → A) (I : Set κ) (L : ℕ) :
    distinguishedProductsAt LLetters I L ⊆
      Set.range (fun w : Fin L → κ => ((List.finRange L).map fun l => LLetters (w l)).prod) := by
  rintro _ ⟨w, rfl, _, rfl⟩
  refine ⟨w.get, ?_⟩
  change ((List.finRange w.length).map (LLetters ∘ w.get)).prod = _
  rw [← List.map_map, ← List.ofFn_eq_map, List.ofFn_get]

/-- One common positive word length suffices to span the identity. -/
theorem one_mem_fixed_length_span
    (LLetters : κ → A) (I : Set κ)
    (h₂ : ∀ x ∈ I, LLetters x ∈ Submodule.span k (distinguishedPairs LLetters I))
    (h₁ : (1 : A) ∈ Submodule.span k (distinguishedWordProducts LLetters I)) :
    ∃ L : ℕ, 0 < L ∧ (1 : A) ∈ Submodule.span k
      (Set.range (fun w : Fin L → κ => ((List.finRange L).map fun l => LLetters (w l)).prod)) := by
  obtain ⟨N, hN⟩ := eventually_mem_distinguished_span LLetters I h₂ h₁
  refine ⟨N + 1, Nat.succ_pos _, ?_⟩
  exact Submodule.span_mono (distinguishedProductsAt_subset_range LLetters I _)
    (hN _ (Nat.le_succ N))

/-- A finite linear combination indexed by a nonempty finite ordinal.
The nonempty index type supplies a term of coefficient zero at the base case. -/
theorem exists_pos_fin_sum_of_span_range {ι M : Type} [Nonempty ι]
    [AddCommMonoid M] [Module k M] (f : ι → M) {x : M}
    (hx : x ∈ Submodule.span k (Set.range f)) :
    ∃ N : ℕ, 0 < N ∧ ∃ (c : Fin N → k) (w : Fin N → ι), ∑ i, c i • f (w i) = x := by
  induction hx using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨i, rfl⟩ := ha
    exact ⟨1, Nat.zero_lt_one, fun _ => 1, fun _ => i, by simp⟩
  | zero =>
    obtain ⟨i⟩ := ‹Nonempty ι›
    exact ⟨1, Nat.zero_lt_one, fun _ => 0, fun _ => i, by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨m, hm, c, v, hv⟩ := ha
    obtain ⟨n, _, d, w, hw⟩ := hb
    refine ⟨m + n, Nat.add_pos_left hm _, Fin.append c d, Fin.append v w, ?_⟩
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right, hv, hw]
  | smul a b _ hb =>
    obtain ⟨m, hm, c, v, hv⟩ := hb
    refine ⟨m, hm, fun i => a * c i, v, ?_⟩
    rw [← hv]
    simp only [mul_smul]
    exact (map_sum (DistribSMul.toAddMonoidHom M a) (fun i => c i • f (v i)) _).symm

/-- Explicit fixed-length identity. A nonempty alphabet permits padding
even for the zero algebra. -/
theorem exists_fixed_length_identity [Nonempty κ]
    (LLetters : κ → A) (I : Set κ)
    (h₂ : ∀ x ∈ I, LLetters x ∈ Submodule.span k (distinguishedPairs LLetters I))
    (h₁ : (1 : A) ∈ Submodule.span k (distinguishedWordProducts LLetters I)) :
    ∃ L : ℕ, 0 < L ∧ ∃ N : ℕ, 0 < N ∧ ∃ (c : Fin N → k) (w : Fin N → Fin L → κ),
      ∑ i, c i • ((List.finRange L).map fun l => LLetters (w i l)).prod = 1 := by
  obtain ⟨L, hL, hspan⟩ := one_mem_fixed_length_span LLetters I h₂ h₁
  exact ⟨L, hL, exists_pos_fin_sum_of_span_range _ hspan⟩

/-- In a nontrivial target algebra the hypothesis on the identity forces
the alphabet to be nonempty. -/
theorem exists_fixed_length_identity_of_nontrivial [Nontrivial A]
    (LLetters : κ → A) (I : Set κ)
    (h₂ : ∀ x ∈ I, LLetters x ∈ Submodule.span k (distinguishedPairs LLetters I))
    (h₁ : (1 : A) ∈ Submodule.span k (distinguishedWordProducts LLetters I)) :
    ∃ L : ℕ, 0 < L ∧ ∃ N : ℕ, 0 < N ∧ ∃ (c : Fin N → k) (w : Fin N → Fin L → κ),
      ∑ i, c i • ((List.finRange L).map fun l => LLetters (w i l)).prod = 1 := by
  have hκ : Nonempty κ := by
    by_contra h
    have he : distinguishedWordProducts LLetters I = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro _ ⟨_, ⟨i, _⟩, _⟩
      exact h ⟨i⟩
    rw [he, Submodule.span_empty, Submodule.mem_bot] at h₁
    exact one_ne_zero h₁
  exact exists_fixed_length_identity LLetters I h₂ h₁

end HaefligerThurston.Interpolation

