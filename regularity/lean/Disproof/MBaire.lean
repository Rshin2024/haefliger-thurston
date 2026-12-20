import Mathlib.Data.Countable.Defs
import Mathlib.Data.Nat.Init

namespace HTNegative.M

/-- In a countable cover of Baire space some member meets every subcylinder
of a fixed nonempty cylinder. No regularity of the covering sets is needed. -/
theorem dense_shape {X : Type} [Countable X] (P : X → (ℕ → ℕ) → Prop)
    (h : ∀ a, ∃ x, P x a) :
    ∃ (x : X) (a : ℕ → ℕ) (N : ℕ), ∀ (b : ℕ → ℕ) (l : ℕ),
      (∀ j, j < N → b j = a j) →
        ∃ c : ℕ → ℕ, (∀ j, j < l → c j = b j) ∧ P x c := by
  classical
  obtain ⟨x₀, _⟩ := h (fun _ => 0)
  let _ : Nonempty X := ⟨x₀⟩
  obtain ⟨e, he⟩ := exists_surjective_nat X
  by_contra bad
  -- Extend any prefix to exclude the i-th member of the cover.
  have extend (i : ℕ) (u : (ℕ → ℕ) × ℕ) :
      ∃ v : (ℕ → ℕ) × ℕ, u.2 ≤ v.2 ∧ i < v.2 ∧
        (∀ j, j < u.2 → v.1 j = u.1 j) ∧
        ∀ c : ℕ → ℕ, (∀ j, j < v.2 → c j = v.1 j) → ¬ P (e i) c := by
    by_contra blocked
    apply bad
    refine ⟨e i, u.1, u.2, ?_⟩
    intro b l hb
    by_contra miss
    apply blocked
    refine ⟨(b, max u.2 (max (i+1) l)), Nat.le_max_left _ _, ?_, hb, ?_⟩
    · exact Nat.lt_of_lt_of_le (Nat.lt_succ_self i)
        (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
    · intro c hc hp
      apply miss
      exact ⟨c, fun j hj => hc j (Nat.lt_of_lt_of_le hj
        (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))), hp⟩
  let u : ℕ → (ℕ → ℕ) × ℕ :=
    Nat.rec (motive := fun _ => (ℕ → ℕ) × ℕ) ((fun _ => 0), 0)
      (fun i v => Classical.choose (extend i v))
  have step (i : ℕ) : (u i).2 ≤ (u (i+1)).2 ∧ i < (u (i+1)).2 ∧
      (∀ j, j < (u i).2 → (u (i+1)).1 j = (u i).1 j) ∧
      ∀ c : ℕ → ℕ, (∀ j, j < (u (i+1)).2 → c j = (u (i+1)).1 j) → ¬ P (e i) c :=
    Classical.choose_spec (extend i (u i))
  have stable (n m : ℕ) (hn : n ≤ m) :
      (u n).2 ≤ (u m).2 ∧ ∀ j, j < (u n).2 → (u m).1 j = (u n).1 j := by
    induction m, hn using Nat.le_induction with
    | base => exact ⟨Nat.le_refl _, fun _ _ => rfl⟩
    | succ m _ ih =>
      refine ⟨Nat.le_trans ih.1 (step m).1, ?_⟩
      intro j hj
      exact ((step m).2.2.1 j (Nat.lt_of_lt_of_le hj ih.1)).trans (ih.2 j hj)
  -- This single sequence extends every chosen prefix.
  let a : ℕ → ℕ := fun j => (u (j+1)).1 j
  have agrees (n j : ℕ) (hj : j < (u n).2) : a j = (u n).1 j := by
    rcases Nat.le_total n (j+1) with hl | hr
    · exact (stable n (j+1) hl).2 j hj
    · exact ((stable (j+1) n hr).2 j (step j).2.1).symm
  obtain ⟨x, hx⟩ := h a
  obtain ⟨i, rfl⟩ := he x
  exact (step i).2.2.2 a (agrees (i+1)) hx

end HTNegative.M
