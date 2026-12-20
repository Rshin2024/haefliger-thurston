import Range.TJoin
import Range.TAdmit

/-! Pulling the address tests back along a legal right translation. -/
namespace HTRange.Admissible
variable {p B : ℕ}

/-- A bounded set of values can be tested by finitely many singleton tests. -/
private theorem boundedTest {f : Addr p → ℕ}
    (hf : ∀ k, Admissible B {a | f a = k}) (P : ℕ → Prop) (N : ℕ)
    (hN : ∀ k, P k → k ≤ N) : Admissible B {a | P (f a)} := by
  classical
  let T := {k : Fin (N + 1) // P k.val}
  have h := Admissible.exists_mem (ι := T)
    (P := fun k a => f a = k.val.val) (fun k => hf k.val.val)
  apply h.congr
  intro a _
  constructor
  · rintro ⟨k, hk⟩
    change P (f a)
    rw [hk]
    exact k.property
  · intro ha
    exact ⟨⟨⟨f a, Nat.lt_succ_of_le (hN (f a) ha)⟩, ha⟩, rfl⟩

/-- On a legal input, each target coordinate fails legality only at bounded
upper endpoint distances of the corresponding source coordinate. -/
theorem legal_join (hB : 0 < B) (w : Addr p) :
    Admissible B {a : Addr p | Legal B (join B a w)} := by
  apply Admissible.forall_mem (P := fun i a =>
    (join B a w).2 i ≤ B ^ (join B a w).1)
  intro i
  have bad := boundedTest (B := B) (f := fun a : Addr p => B ^ a.1 - a.2 i)
    (Admissible.high i) (fun k => B ^ w.1 * k < w.2 i) (w.2 i)
    (fun k hk => (Nat.le_mul_of_pos_left k (pow_pos hB w.1)).trans hk.le)
  apply bad.compl.congr
  intro a ha
  change (¬ B ^ w.1 * (B ^ a.1 - a.2 i) < w.2 i) ↔
    B ^ w.1 * a.2 i + w.2 i ≤ B ^ (a.1 + w.1)
  rw [not_lt, Nat.mul_sub, Nat.le_sub_iff_add_le (Nat.mul_le_mul_left _ (ha i)),
    pow_add, Nat.mul_comm (B ^ a.1), Nat.add_comm]

/-- Restriction to the partial map includes legality of the output.
In the congruence case this is exactly where the target test is valid. -/
theorem joinPreimage {D : Set (Addr p)} (hD : Admissible B D) (hB : 0 < B) (w : Addr p) :
    Admissible B {a | Legal B (join B a w) ∧ join B a w ∈ D} := by
  have hl := legal_join hB w
  have hc : 0 < B ^ w.1 := pow_pos hB _
  induction hD with
  | all =>
    apply hl.congr
    intro a _
    simp
  | depth k =>
    exact hl.inter (boundedTest (f := fun a : Addr p => a.1) Admissible.depth
      (fun t => t + w.1 = k) k (by intro t ht; omega))
  | low i k =>
    exact hl.inter (boundedTest (f := fun a : Addr p => a.2 i) (Admissible.low i)
      (fun t => B ^ w.1 * t + w.2 i = k) k (by
        intro t ht
        exact (Nat.le_mul_of_pos_left t hc).trans (by omega)))
  | high i k =>
    have pre := boundedTest (B := B) (f := fun a : Addr p => B ^ a.1 - a.2 i)
      (Admissible.high i) (fun t => B ^ w.1 * t - w.2 i = k) (k + w.2 i) (by
        intro t ht
        exact (Nat.le_mul_of_pos_left t hc).trans (by omega))
    apply hl.inter
    apply pre.congr
    intro a _
    change B ^ w.1 * (B ^ a.1 - a.2 i) - w.2 i = k ↔
      B ^ (a.1 + w.1) - (B ^ w.1 * a.2 i + w.2 i) = k
    rw [pow_add, Nat.mul_comm (B ^ a.1), Nat.mul_sub, Nat.sub_sub]
  | res i k b =>
    have pre := boundedTest (B := B) (f := fun a : Addr p => a.2 i % B ^ k)
      (Admissible.res i k)
      (fun t => t < B ^ k ∧ (B ^ w.1 * t + w.2 i) % B ^ k = b) (B ^ k)
      (fun _ h => h.1.le)
    apply hl.inter
    apply pre.congr
    intro a _
    have eq : (B ^ w.1 * (a.2 i % B ^ k) + w.2 i) % B ^ k =
        (B ^ w.1 * a.2 i + w.2 i) % B ^ k :=
      ((Nat.mod_modEq (a.2 i) (B ^ k)).mul_left (B ^ w.1)).add_right (w.2 i)
    change a.2 i % B ^ k < B ^ k ∧
      (B ^ w.1 * (a.2 i % B ^ k) + w.2 i) % B ^ k = b ↔
      (B ^ w.1 * a.2 i + w.2 i) % B ^ k = b
    rw [eq, and_iff_right (Nat.mod_lt _ (pow_pos hB k))]
  | compl _ ih =>
    apply (hl.inter ih.compl).congr
    intro a _
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_compl_iff]
    tauto
  | inter _ _ ih₁ ih₂ =>
    apply (ih₁.inter ih₂).congr
    intro a _
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    tauto
  | union _ _ ih₁ ih₂ =>
    apply (ih₁.union ih₂).congr
    intro a _
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    tauto
  | congr _ h ih =>
    apply ih.congr
    intro a _
    exact and_congr_right fun hleg => h (join B a w) hleg

end HTRange.Admissible
