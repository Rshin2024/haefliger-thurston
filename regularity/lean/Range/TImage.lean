import Range.TAdmit
import Mathlib.Data.Nat.ModEq

/-! Direct images of admissible grid tests by a fixed right translation. -/
namespace HTRange.Admissible

variable {p B : ℕ}

/-- The range is cut out by lower bounds and one residue per coordinate. -/
theorem joinRange (B : ℕ) (w : Addr p) :
    Admissible B (Set.range fun a => join B a w) := by
  have hc := forall_mem (P := fun i (a : Addr p) =>
      w.2 i ≤ a.2 i ∧ a.2 i % B ^ w.1 = w.2 i % B ^ w.1)
    (fun i => (le_low B i (w.2 i)).inter (res i w.1 (w.2 i % B ^ w.1)))
  apply ((le_depth B w.1).inter hc).congr
  intro a _
  change (w.1 ≤ a.1 ∧ ∀ i, w.2 i ≤ a.2 i ∧ a.2 i % B ^ w.1 = w.2 i % B ^ w.1) ↔
    ∃ x : Addr p, join B x w = a
  constructor
  · rintro ⟨hd, ht⟩
    have hv (i : Fin p) : ∃ t : ℕ, a.2 i = w.2 i + B ^ w.1 * t :=
      (Nat.modEq_iff_exists_eq_add (ht i).1).mp (ht i).2.symm
    refine ⟨(a.1 - w.1, fun i => Classical.choose (hv i)),
      Prod.ext (Nat.sub_add_cancel hd) (funext fun i => ?_)⟩
    exact (Nat.add_comm _ _).trans (Classical.choose_spec (hv i)).symm
  · rintro ⟨x,rfl⟩
    exact ⟨Nat.le_add_left _ _, fun i => ⟨Nat.le_add_left _ _, Nat.ModEq.modulus_mul_add⟩⟩

private theorem legal_source (hB : 0 < B) (w : Addr p) {a : Addr p}
    (ha : Legal B (join B a w)) : Legal B a := by
  intro i
  have h := ha i
  simp only [join, pow_add, Nat.mul_comm (B ^ a.1)] at h
  exact Nat.le_of_mul_le_mul_left ((Nat.le_add_right _ _).trans h) (pow_pos hB _)

private theorem high_shift (w : Addr p) {a : Addr p} (ha : Legal B (join B a w)) (i : Fin p) :
    B ^ w.1 * (B ^ a.1 - a.2 i) =
      B ^ (join B a w).1 - (join B a w).2 i + w.2 i := by
  have h := ha i
  simp only [join, pow_add, Nat.mul_comm (B ^ a.1), Nat.mul_sub_left_distrib] at h ⊢
  omega

/-- Transport the test on legal outputs, where the source is legal too. -/
private theorem translated_test {D : Set (Addr p)} (hD : Admissible B D)
    (hB : 0 < B) (w : Addr p) :
    ∃ S, Admissible B S ∧ ∀ a, Legal B (join B a w) → (a ∈ D ↔ join B a w ∈ S) := by
  induction hD with
  | all => exact ⟨_, all, fun _ _ => Iff.rfl⟩
  | depth k =>
    exact ⟨_, depth (k + w.1), fun _ _ =>
      ⟨fun h => congrArg (· + w.1) h, Nat.add_right_cancel⟩⟩
  | low i b =>
    refine ⟨_, low i (B^w.1 * b + w.2 i), fun a _ => ?_⟩
    change a.2 i = b ↔ B^w.1 * a.2 i + w.2 i = B^w.1 * b + w.2 i
    exact ⟨congrArg (fun x => B^w.1 * x + w.2 i),
      fun h => Nat.eq_of_mul_eq_mul_left (pow_pos hB _) (Nat.add_right_cancel h)⟩
  | high i b =>
    by_cases hb : w.2 i ≤ B^w.1 * b
    · refine ⟨_, high i (B^w.1 * b - w.2 i), fun a ha => ?_⟩
      change B^a.1 - a.2 i = b ↔
        B^(join B a w).1 - (join B a w).2 i = B^w.1 * b - w.2 i
      have hh := high_shift w ha i
      constructor
      · intro e
        rw [e] at hh
        omega
      · intro e
        apply Nat.eq_of_mul_eq_mul_left (pow_pos hB w.1)
        omega
    · refine ⟨_, empty B, fun a ha => ?_⟩
      have hn : B^a.1 - a.2 i ≠ b := by
        intro e
        have hh := high_shift w ha i
        rw [e] at hh
        omega
      simp [hn]
  | res i k b =>
    by_cases hb : b < B^k
    · refine ⟨_, res i (w.1 + k) ((B^w.1 * b + w.2 i) % B^(w.1 + k)), fun a _ => ?_⟩
      change a.2 i % B^k = b ↔
        Nat.ModEq (B^(w.1 + k)) (B^w.1 * a.2 i + w.2 i) (B^w.1 * b + w.2 i)
      rw [pow_add, Nat.ModEq.add_iff_right (Nat.ModEq.refl (w.2 i)),
        Nat.ModEq.mul_left_cancel_iff' (pow_pos hB w.1).ne', Nat.ModEq, Nat.mod_eq_of_lt hb]
    · refine ⟨_, empty B, fun a _ => ?_⟩
      have hn : a.2 i % B^k ≠ b := (lt_of_lt_of_le (Nat.mod_lt _ (pow_pos hB k))
        (not_lt.mp hb)).ne
      simp [hn]
  | compl _ ih =>
    obtain ⟨S,hS,e⟩ := ih
    exact ⟨_, hS.compl, fun a ha => not_congr (e a ha)⟩
  | inter _ _ ih ik =>
    obtain ⟨S,hS,e⟩ := ih
    obtain ⟨T,hT,f⟩ := ik
    exact ⟨_, hS.inter hT, fun a ha => and_congr (e a ha) (f a ha)⟩
  | union _ _ ih ik =>
    obtain ⟨S,hS,e⟩ := ih
    obtain ⟨T,hT,f⟩ := ik
    exact ⟨_, hS.union hT, fun a ha => or_congr (e a ha) (f a ha)⟩
  | congr _ h ih =>
    obtain ⟨S,hS,e⟩ := ih
    exact ⟨S, hS, fun a ha => (h a (legal_source hB w ha)).symm.trans (e a ha)⟩

/-- Fixed right translations preserve admissibility of direct images. -/
theorem joinImage {D : Set (Addr p)} (hD : Admissible B D) (hB : 0 < B) (w : Addr p) :
    Admissible B ((fun a => join B a w) '' D) := by
  obtain ⟨S,hS,e⟩ := translated_test hD hB w
  apply ((joinRange B w).inter hS).congr
  intro a ha
  constructor
  · rintro ⟨⟨x,rfl⟩,hx⟩
    exact ⟨x,(e x ha).mpr hx,rfl⟩
  · rintro ⟨x,hx,rfl⟩
    exact ⟨⟨x,rfl⟩,(e x ha).mp hx⟩

end HTRange.Admissible
