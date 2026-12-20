import Disproof.AManyDefs
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Nat.Pairing

/-! Finite bit tests separate any chosen branch from a finite list of others.
Pairing the test index with a second natural number repeats each test cofinally. -/
noncomputable section
namespace HTNegative.Many
open M

theorem masks :
    ∃ (active : Branch → ℕ → Bool) (slot : ℕ → ℕ → ℕ),
      (∀ d n, n ≤ slot d n) ∧
      ∀ {l : ℕ} (t : Fin l → Branch), Function.Injective t →
        ∀ i : Fin l, ∃ d : ℕ, ∀ n (j : Fin l), active (t j) (slot d n) = true ↔ j = i := by
  classical
  let Label := Σ k : ℕ, Fin k → ℕ × Bool
  let : Nonempty Label := ⟨⟨0, Fin.elim0⟩⟩
  obtain ⟨labels, onto⟩ := exists_surjective_nat Label
  let agrees (b : Branch) (c : Label) : Prop :=
    ∀ a : Fin c.1, b (c.2 a).1 = (c.2 a).2
  refine ⟨fun b k => decide (agrees b (labels (Nat.unpair k).1)),
    Nat.pair, Nat.right_le_pair, ?_⟩
  intro l t ht i
  have separate (j : Fin l) : ∃ k : ℕ, t j k = t i k → j = i := by
    by_cases h : j = i
    · exact ⟨0, fun _ => h⟩
    obtain ⟨k, hk⟩ := Function.ne_iff.mp (ht.ne h)
    exact ⟨k, fun e => (hk e).elim⟩
  choose k hk using separate
  obtain ⟨d, hd⟩ := onto ⟨l, fun j => (k j, t i (k j))⟩
  refine ⟨d, ?_⟩
  intro n j
  simp only [Nat.unpair_pair, hd, decide_eq_true_eq]
  constructor
  · exact fun h => hk j (h j)
  · rintro rfl
    exact fun _ => rfl

end HTNegative.Many
