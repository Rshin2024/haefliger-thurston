import FirstOrder.AChainDef
import FirstOrder.MIndex

/-! # The comparison required of a placement of the full relation -/

namespace HTFirst.S

/-- One placement works for every pair of injections and every choice of
cycle and diagonal primitive within its two endpoint budgets. -/
abbrev Comparison (n p : ℕ) [NeZero n] (I T : Type) [Countable I] [Countable T] : Prop :=
  ∀ (P : I × T → ℝ), (∀ z, 1 ≤ P z) →
    ∃ L : A.Place n I T, L.P = P ∧ (∀ i t, L.active i t) ∧
      ∀ {D : Type} [Countable D] (s t : D ↪ T) (Q : I × D → ℝ),
        (∀ z, 1 ≤ Q z) → (∀ z, Q z ≤ P (z.1, s z.2)) → (∀ z, Q z ≤ P (z.1, t z.2)) →
        ∀ x : (X n (I × D)).A, x ∈ (X n (I × D)).complex.cycles p →
          x ∈ A.Fits (n := n) Q →
        ∀ W : (X n (I × (D × Bool))).A, W ∈ (X n (I × (D × Bool))).grade (p + 1) →
          W ∈ A.Fits (n := n) (fun z : I × (D × Bool) => Q (z.1, z.2.1)) →
          (X n (I × (D × Bool))).d W = (twin n I D).linear x -
            (twin_branch n I D false).linear x - (twin_branch n I D true).linear x →
          A.pack L ((put n I t).linear x) - A.pack L ((put n I s).linear x) ∈
            (X n I).complex.bounds p

end HTFirst.S
