import InterpConditions
import InterpWordsTarget

/-!
# Supplying the fixed-length data of the static interpolation hypothesis

Choose one target operator for each moving subset. The hypotheses concern
their simultaneous membership in the distinguished span and their action
on the images of the block generators.
-/

namespace HaefligerThurston.Interpolation
variable {k Γ J A : Type} [Field k] [Ring A] [Algebra k A]

theorem exists_static_of_distinguished_target [Nonempty Γ]
    (g : Γ → Option J → A) (χ : Γ → k) (I : Set Γ) (T : Finset J → A)
    (hc : ∀ i j : Option J, i ≠ j → ∀ x y, Commute (g x i) (g y j))
    (ha : ∀ s : Finset J, ∀ S : Subalgebra k (A × k),
      (∀ x, (g x none + block g s x, χ x) ∈ S) → ((0 : A), (1 : k)) ∈ S)
    (h₂ : ∀ x ∈ I, (fun s => block g s x) ∈ Submodule.span k
      (distinguishedPairs (fun y s => block g s y) I))
    (hT : T ∈ Submodule.span k (distinguishedWordProducts (fun y s => block g s y) I))
    (hfix : ∀ s x, T s * block g s x = block g s x) :
    ∃ L : ℕ, 0 < L ∧ ∃ N : ℕ, 0 < N ∧ ∃ (c : Fin N → k) (w : Fin N → Fin L → Γ),
      Static g χ c w := by
  obtain ⟨L, hL, N, hN, c, w, hw⟩ :=
    exists_simultaneous_fixed_length_target (fun y s => block g s y) I T h₂ hT
  refine ⟨L, hL, N, hN, c, w, hc, ha, ?_⟩
  intro s x
  have he : words c w (block g s) = T s := hw s
  rw [he, hfix]

end HaefligerThurston.Interpolation
