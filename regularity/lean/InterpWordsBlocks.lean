import InterpWords
import Mathlib.Algebra.Algebra.Subalgebra.Operations
import Mathlib.Algebra.Algebra.Pi
import Mathlib.LinearAlgebra.Matrix.Basis

/-!
# Fixed-length identities on tuples of representations

The span of words with a distinguished letter is closed under multiplication
on both sides by the generated algebra. In a full product of matrix algebras,
one nonzero distinguished action in each block then supplies all diagonal
matrix units. Projection gives the same finite identity on every block.
-/

namespace HaefligerThurston.Interpolation
variable {k κ A : Type} [Field k] [Ring A] [Algebra k A]

/-- A linear combination of commutators with a distinguished first entry
is a linear combination of pairs with a distinguished entry. -/
theorem distinguished_pairs_of_commutators
    (LLetters : κ → A) (I : Set κ)
    (h : ∀ x ∈ I, LLetters x ∈ Submodule.span k
      {a | ∃ y ∈ I, ∃ z : κ, LLetters y * LLetters z - LLetters z * LLetters y = a}) :
    ∀ x ∈ I, LLetters x ∈ Submodule.span k (distinguishedPairs LLetters I) := by
  intro x hx
  refine Submodule.span_le.mpr ?_ (h x hx)
  rintro _ ⟨y, hy, z, rfl⟩
  exact Submodule.sub_mem _ (Submodule.subset_span ⟨y, z, Or.inl hy, rfl⟩)
    (Submodule.subset_span ⟨z, y, Or.inr hy, rfl⟩)

/-- The distinguished span is a two-sided ideal in the generated algebra. -/
theorem distinguished_span_mul
    (LLetters : κ → A) (I : Set κ) {a : A} (ha : a ∈ Algebra.adjoin k (Set.range LLetters)) :
    ∀ b ∈ Submodule.span k (distinguishedWordProducts LLetters I),
      a * b ∈ Submodule.span k (distinguishedWordProducts LLetters I) ∧
      b * a ∈ Submodule.span k (distinguishedWordProducts LLetters I) := by
  induction ha using Algebra.adjoin_induction with
  | mem a ha =>
    obtain ⟨x, rfl⟩ := ha
    intro b hb
    induction hb using Submodule.span_induction with
    | mem b hb =>
      obtain ⟨w, ⟨y, hy, hI⟩, rfl⟩ := hb
      constructor
      · refine Submodule.subset_span ⟨x :: w, ⟨y, List.mem_cons_of_mem _ hy, hI⟩, ?_⟩
        rw [List.map_cons, List.prod_cons]
      · refine Submodule.subset_span ⟨w ++ [x], ⟨y, List.mem_append_left _ hy, hI⟩, ?_⟩
        simp [List.prod_append]
    | zero =>
      rw [mul_zero, zero_mul]
      exact ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩
    | add b c _ _ hb hc =>
      rw [mul_add, add_mul]
      exact ⟨Submodule.add_mem _ hb.1 hc.1, Submodule.add_mem _ hb.2 hc.2⟩
    | smul r b _ hb =>
      rw [mul_smul_comm, smul_mul_assoc]
      exact ⟨Submodule.smul_mem _ r hb.1, Submodule.smul_mem _ r hb.2⟩
  | algebraMap r =>
    intro b hb
    rw [← Algebra.commutes, ← Algebra.smul_def]
    exact ⟨Submodule.smul_mem _ r hb, Submodule.smul_mem _ r hb⟩
  | add x y _ _ hx hy =>
    intro b hb
    rw [add_mul, mul_add]
    exact ⟨Submodule.add_mem _ (hx b hb).1 (hy b hb).1,
      Submodule.add_mem _ (hx b hb).2 (hy b hb).2⟩
  | mul x y _ _ hx hy =>
    intro b hb
    rw [mul_assoc, ← mul_assoc b x y]
    exact ⟨(hx _ (hy b hb).1).1, (hy _ (hx b hb).2).2⟩

/-- Evaluation on any component preserves the order of the letters. -/
theorem exists_simultaneous_fixed_length_identity [Nonempty κ]
    {J : Type} {B : J → Type} [∀ j, Ring (B j)] [∀ j, Algebra k (B j)]
    (LLetters : κ → ∀ j, B j) (I : Set κ)
    (h₂ : ∀ x ∈ I, LLetters x ∈ Submodule.span k (distinguishedPairs LLetters I))
    (h₁ : 1 ∈ Submodule.span k (distinguishedWordProducts LLetters I)) :
    ∃ L : ℕ, 0 < L ∧ ∃ N : ℕ, 0 < N ∧ ∃ (c : Fin N → k) (w : Fin N → Fin L → κ),
      ∀ j, ∑ i, c i • ((List.finRange L).map fun l => LLetters (w i l) j).prod = 1 := by
  obtain ⟨L, hL, N, hN, c, w, hw⟩ := exists_fixed_length_identity LLetters I h₂ h₁
  refine ⟨L, hL, N, hN, c, w, fun j => ?_⟩
  have he := congrArg (Pi.evalAlgHom k B j) hw
  simp only [map_sum, map_smul, map_list_prod, List.map_map, map_one] at he
  exact he

/-- On a finite tuple of full matrix blocks, nonzero distinguished action
on each block puts the identity in the distinguished span. -/
theorem one_mem_distinguished_span_of_matrix_blocks
    {J : Type} [Fintype J] {n : J → Type} [∀ j, Fintype (n j)] [∀ j, DecidableEq (n j)]
    (LLetters : κ → ∀ j, Matrix (n j) (n j) k) (I : Set κ)
    (hfull : Algebra.adjoin k (Set.range LLetters) = ⊤)
    (hact : ∀ j, ∃ x ∈ I, LLetters x j ≠ 0) :
    1 ∈ Submodule.span k (distinguishedWordProducts LLetters I) := by
  classical
  let B := fun j => Matrix (n j) (n j) k
  let T := Submodule.span k (distinguishedWordProducts LLetters I)
  have hprod (a b c : ∀ j, B j) (hb : b ∈ T) : a * b * c ∈ T := by
    have ha : a ∈ Algebra.adjoin k (Set.range LLetters) := by rw [hfull]; trivial
    have hc : c ∈ Algebra.adjoin k (Set.range LLetters) := by rw [hfull]; trivial
    exact (distinguished_span_mul LLetters I hc _ (distinguished_span_mul LLetters I ha b hb).1).2
  have hu (j : J) (t : n j) : Pi.single (M := B) j (Matrix.single t t 1) ∈ T := by
    obtain ⟨x, hx, hne⟩ := hact j
    have hex : ∃ r s, LLetters x j r s ≠ 0 := by
      by_contra h
      apply hne
      ext r s
      exact by_contra fun h' => h ⟨r, s, h'⟩
    obtain ⟨r, s, hrs⟩ := hex
    have hletter : LLetters x ∈ T :=
      Submodule.subset_span ⟨[x], ⟨x, by simp, hx⟩, by simp⟩
    have hz := hprod (Pi.single (M := B) j (Matrix.single t r (LLetters x j r s)⁻¹))
      (LLetters x) (Pi.single (M := B) j (Matrix.single s t 1)) hletter
    rw [← Pi.single_mul_left, ← Pi.single_mul, Matrix.single_mul_mul_single,
      inv_mul_cancel₀ hrs, one_mul] at hz
    exact hz
  have hJ (j : J) : Pi.single (M := B) j 1 ∈ T := by
    have he : Pi.single (M := B) j 1 =
        ∑ t : n j, Pi.single (M := B) j (Matrix.single t t 1) := by
      funext i
      rw [Finset.sum_apply]
      by_cases hi : i = j
      · subst i
        simp only [Pi.single_eq_same]
        exact Matrix.sum_single_one.symm
      · simp only [Pi.single_eq_of_ne hi, Finset.sum_const_zero]
    rw [he]
    exact T.sum_mem fun t _ => hu j t
  have he : ∑ j, Pi.single (M := B) j 1 = (1 : ∀ j, B j) := Finset.univ_sum_single 1
  rw [← he]
  exact T.sum_mem fun j _ => hJ j

/-- One finite list of words and coefficients gives the identity in every
block of the representation, with every word of the same positive length. -/
theorem fixed_length_identity_of_matrix_blocks [Nonempty κ]
    {J : Type} [Fintype J] {n : J → Type} [∀ j, Fintype (n j)] [∀ j, DecidableEq (n j)]
    (LLetters : κ → ∀ j, Matrix (n j) (n j) k) (I : Set κ)
    (hfull : Algebra.adjoin k (Set.range LLetters) = ⊤)
    (hact : ∀ j, ∃ x ∈ I, LLetters x j ≠ 0)
    (hcom : ∀ x ∈ I, LLetters x ∈ Submodule.span k
      {a | ∃ y ∈ I, ∃ z : κ, LLetters y * LLetters z - LLetters z * LLetters y = a}) :
    ∃ L : ℕ, 0 < L ∧ ∃ N : ℕ, 0 < N ∧ ∃ (c : Fin N → k) (w : Fin N → Fin L → κ),
      ∀ j, ∑ i, c i • ((List.finRange L).map fun l => LLetters (w i l) j).prod = 1 :=
  exists_simultaneous_fixed_length_identity LLetters I
    (distinguished_pairs_of_commutators LLetters I hcom)
    (one_mem_distinguished_span_of_matrix_blocks LLetters I hfull hact)

end HaefligerThurston.Interpolation

