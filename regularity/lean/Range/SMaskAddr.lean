import Range.TBase

/-! Address masks for a whole side of a shape and the single initial address. -/
noncomputable section
namespace HTRange.S

variable {p B : ℕ}

def sideSet (s : Shape p B) (i : Fin p) (e : ℕ) : Set (Addr p) :=
  {a | ∀ v, (join B a (s.V v)).2 i = e * B ^ (join B a (s.V v)).1}

private theorem all_tests {ι : Type} [Fintype ι] (P : ι → Addr p → Prop)
    (hP : ∀ i, Admissible B {a | P i a}) :
    Admissible B {a | ∀ i, P i a} := by
  classical
  have h (s : Finset ι) : Admissible B {a | ∀ i ∈ s, P i a} := by
    induction s using Finset.induction_on with
    | empty =>
      apply (Admissible.all (B := B) (p := p)).congr
      intro a _
      simp
    | insert i s _ ih =>
      apply ((hP i).inter ih).congr
      intro a _
      simp
  simpa using h Finset.univ

private theorem no_tests (P : Addr p → Prop) (h : ∀ a, Legal B a → ¬ P a) :
    Admissible B {a | P a} := by
  apply (Admissible.all (B := B) (p := p)).compl.congr
  intro a ha
  simp [h a ha]

private theorem side_low (hB : 0 < B) (v : Addr p) (i : Fin p) :
    Admissible B {a | (join B a v).2 i = 0} := by
  by_cases h : v.2 i = 0
  · apply (Admissible.low i 0).congr
    intro a _
    simp [join, h, hB.ne']
  · apply no_tests
    intro a _
    change B ^ v.1 * a.2 i + v.2 i ≠ 0
    omega

private theorem side_high (hB : 0 < B) (v : Addr p) (i : Fin p) :
    Admissible B {a | (join B a v).2 i = B ^ (join B a v).1} := by
  have eqn (a : Addr p) (ha : Legal B a) :
      (join B a v).2 i = B ^ (join B a v).1 ↔
        B ^ v.1 * (B ^ a.1 - a.2 i) = v.2 i := by
    simp only [join, pow_add, Nat.mul_comm (B ^ a.1), Nat.mul_sub_left_distrib]
    have h := Nat.mul_le_mul_left (B ^ v.1) (ha i)
    omega
  by_cases h : ∃ b, B ^ v.1 * b = v.2 i
  · obtain ⟨b,hb⟩ := h
    apply (Admissible.high i b).congr
    intro a ha
    change B ^ a.1 - a.2 i = b ↔ (join B a v).2 i = B ^ (join B a v).1
    rw [eqn a ha, ← hb]
    exact ⟨congrArg (B ^ v.1 * ·), Nat.eq_of_mul_eq_mul_left (pow_pos hB _)⟩
  · apply no_tests
    intro a ha he
    exact h ⟨_, (eqn a ha).mp he⟩

theorem sideSet_admissible (hB : 0 < B) (s : Shape p B) (i : Fin p) (e : ℕ)
    (he : e ≤ 1) : Admissible B (sideSet s i e) := by
  unfold sideSet
  apply all_tests
  intro v
  rcases (show e = 0 ∨ e = 1 by omega) with rfl | rfl
  · simpa only [zero_mul] using side_low hB (s.V v) i
  · simpa only [one_mul] using side_high hB (s.V v) i

theorem root_admissible (p B : ℕ) : Admissible B ({0} : Set (Addr p)) := by
  have h := all_tests (B := B) (fun (i : Fin p) (a : Addr p) => a.2 i = 0)
    (fun i => Admissible.low i 0)
  apply ((Admissible.depth 0).inter h).congr
  intro a _
  change (a.1 = 0 ∧ ∀ i, a.2 i = 0) ↔ a = 0
  exact ⟨fun h => Prod.ext h.1 (funext h.2), fun h => h ▸ ⟨rfl, fun _ => rfl⟩⟩

end HTRange.S
