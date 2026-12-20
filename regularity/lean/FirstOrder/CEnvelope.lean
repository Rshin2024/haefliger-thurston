import FirstOrder.Base

/-! A common bound at each slot for the finitely many incident endpoint costs. -/

namespace HTFirst.C

theorem envelope {I T : Type} {k : ℕ} {D : Fin k → Type}
    (s t : ∀ c, D c ↪ T) (B : I × T → ℝ) (Q : ∀ c, I × D c → ℝ) :
    ∃ P : I × T → ℝ, (∀ z, 1 ≤ P z) ∧ (∀ z, B z ≤ P z) ∧
      (∀ c (z : I × D c), Q c z ≤ P (z.1, s c z.2)) ∧
      (∀ c (z : I × D c), Q c z ≤ P (z.1, t c z.2)) := by
  let cost (e : ∀ c, D c ↪ T) (z : I × T) (c : Fin k) :=
    Function.extend (e c) (fun x => Q c (z.1, x)) (fun _ => 0) z.2
  let both (z : I × T) (c : Fin k) := max (cost s z c) (cost t z c)
  have hb (z : I × T) : ∃ M : ℝ, ∀ c, both z c ≤ M := by
    obtain ⟨M, hM⟩ := (Set.finite_range (both z)).bddAbove
    exact ⟨M, fun c => hM (Set.mem_range_self c)⟩
  choose M hM using hb
  refine ⟨fun z => max (max 1 (B z)) (M z), ?_, ?_, ?_, ?_⟩
  · exact fun z => (le_max_left _ _).trans (le_max_left _ _)
  · exact fun z => (le_max_right _ _).trans (le_max_left _ _)
  · intro c z
    have h := (le_max_left _ _).trans (hM (z.1, s c z.2) c)
    simp only [cost, (s c).injective.extend_apply] at h
    exact h.trans (le_max_right _ _)
  · intro c z
    have h := (le_max_right _ _).trans (hM (z.1, t c z.2) c)
    simp only [cost, (t c).injective.extend_apply] at h
    exact h.trans (le_max_right _ _)

end HTFirst.C
