import Orbit.ARieszDefs

/-! # Transporting the energy bound to any finite set of distinct classes -/
namespace HTOrbit

/-- Each represented class contributes the same value at a point where the
selector is one. Distinct classes give distinct selected points. -/
theorem A_transport {G : Type} {tie : G → G → Prop} (he : Equivalence tie)
    (V F : G → ℝ) (ht : ∀ a b, tie a b → V a = V b)
    (hf : ∀ a, ∃ b, tie a b ∧ F b = 1) {w : ℝ}
    (hw : ∀ S : Finset G, (∑ a ∈ S, (F a * V a)^2) ≤ w)
    (S : Finset G) (hs : ∀ a ∈ S, ∀ b ∈ S, tie a b → a = b) :
    (∑ a ∈ S, (V a)^2) ≤ w := by
  classical
  choose r hr hF using hf
  have hi : Set.InjOn r (↑S : Set G) := by
    intro a ha b hb hab
    exact hs a ha b hb (he.trans (hr a) (he.symm (hab.symm ▸ hr b)))
  have h := hw (S.image r)
  rw [Finset.sum_image hi] at h
  refine le_trans (le_of_eq (Finset.sum_congr rfl ?_)) h
  intro a _
  rw [hF a, one_mul, ht a _ (hr a)]

end HTOrbit
