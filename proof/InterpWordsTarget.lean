import InterpWords
import Mathlib.Algebra.Algebra.Pi

/-!
# Fixed-length words for arbitrary targets

The same argument applies to a target operator in the distinguished span,
including an operator that is a projection on some factors.
-/

namespace HaefligerThurston.Interpolation
variable {k κ A : Type} [Field k] [Ring A] [Algebra k A]

/-- A target in the distinguished span has a fixed positive length. -/
theorem target_mem_fixed_length_span
    (LLetters : κ → A) (I : Set κ) (T : A)
    (h₂ : ∀ x ∈ I, LLetters x ∈ Submodule.span k (distinguishedPairs LLetters I))
    (hT : T ∈ Submodule.span k (distinguishedWordProducts LLetters I)) :
    ∃ L : ℕ, 0 < L ∧ T ∈ Submodule.span k
      (Set.range (fun w : Fin L → κ => ((List.finRange L).map fun l => LLetters (w l)).prod)) := by
  obtain ⟨N, hN⟩ := eventually_mem_distinguished_span LLetters I h₂ hT
  refine ⟨N + 1, Nat.succ_pos _, ?_⟩
  exact Submodule.span_mono (distinguishedProductsAt_subset_range LLetters I _)
    (hN _ (Nat.le_succ N))

/-- An explicit finite expression for the target by words of one length. -/
theorem exists_fixed_length_target [Nonempty κ]
    (LLetters : κ → A) (I : Set κ) (T : A)
    (h₂ : ∀ x ∈ I, LLetters x ∈ Submodule.span k (distinguishedPairs LLetters I))
    (hT : T ∈ Submodule.span k (distinguishedWordProducts LLetters I)) :
    ∃ L : ℕ, 0 < L ∧ ∃ N : ℕ, 0 < N ∧ ∃ (c : Fin N → k) (w : Fin N → Fin L → κ),
      ∑ i, c i • ((List.finRange L).map fun l => LLetters (w i l)).prod = T := by
  obtain ⟨L, hL, hspan⟩ := target_mem_fixed_length_span LLetters I T h₂ hT
  exact ⟨L, hL, exists_pos_fin_sum_of_span_range _ hspan⟩

/-- In a tuple of representations one length, one word list and one set of
coefficients work simultaneously in all components. -/
theorem exists_simultaneous_fixed_length_target [Nonempty κ]
    {J : Type} {B : J → Type} [∀ j, Ring (B j)] [∀ j, Algebra k (B j)]
    (LLetters : κ → ∀ j, B j) (I : Set κ) (T : ∀ j, B j)
    (h₂ : ∀ x ∈ I, LLetters x ∈ Submodule.span k (distinguishedPairs LLetters I))
    (hT : T ∈ Submodule.span k (distinguishedWordProducts LLetters I)) :
    ∃ L : ℕ, 0 < L ∧ ∃ N : ℕ, 0 < N ∧ ∃ (c : Fin N → k) (w : Fin N → Fin L → κ),
      ∀ j, ∑ i, c i • ((List.finRange L).map fun l => LLetters (w i l) j).prod = T j := by
  obtain ⟨L, hL, N, hN, c, w, hw⟩ := exists_fixed_length_target LLetters I T h₂ hT
  refine ⟨L, hL, N, hN, c, w, fun j => ?_⟩
  have he := congrArg (Pi.evalAlgHom k B j) hw
  simp only [map_sum, map_smul, map_list_prod, List.map_map] at he
  exact he

end HaefligerThurston.Interpolation
