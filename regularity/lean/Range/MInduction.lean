import Range.MCompare
import Range.MFull

/-!
# Integral plot vanishing from the geometric projection theorem

The inductive assertion keeps the full marked complexes in all lower
degrees, simultaneously for every finite collection of block lengths.
All numerical restrictions enter through the geometric projection theorem.
-/
noncomputable section
namespace HTRange

variable {n r p : ℕ}

theorem fill_step (low : Lower n r p)
    (kill : ∀ (M : Marks) [Nonempty M.B], Kill n r p M) :
    Fill (X n r Set.univ) p ∧ ∀ M : Marks, Fill (Y n r M Set.univ) p :=
  full_of_active (fun M _ => active_step low kill M)

theorem marked_range
    (geo : ∀ j : ℕ, 0 < j → j ≤ p → Lower n r j →
      ∀ (M : Marks) [Nonempty M.B], Kill n r j M)
    (j : ℕ) (hj : j ≤ p) :
    Fill (X n r Set.univ) j ∧ ∀ M : Marks, Fill (Y n r M Set.univ) j := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    rcases Nat.eq_zero_or_pos j with e | pos
    · subst j
      exact ⟨fill_zero _,fun _ => fill_zero _⟩
    have low : Lower n r j := fun M i hi => (ih i hi (hi.le.trans hj)).2 M
    exact fill_step low (geo j pos hj low)

theorem range_fill (_hr : 2 ≤ r) (_hn : p * (r-1) < n)
    (geo : ∀ j : ℕ, 0 < j → j ≤ p → Lower n r j →
      ∀ (M : Marks) [Nonempty M.B], Kill n r j M) :
    ∀ j : ℕ, j ≤ p → Fill (X n r Set.univ) j :=
  fun j hj => (marked_range geo j hj).1

theorem range_from_geometry (hr : 2 ≤ r) (hn : p * (r-1) < n)
    (geo : ∀ j : ℕ, 2 ≤ r → 0 < j → j * (r-1) < n → Lower n r j →
      ∀ (M : Marks) [Nonempty M.B], Kill n r j M) :
    ∀ j : ℕ, j ≤ p → Fill (X n r Set.univ) j :=
  range_fill hr hn (fun j hj hle =>
    geo j hr hj ((Nat.mul_le_mul_right _ hle).trans_lt hn))

#print axioms HTRange.active_step
#print axioms HTRange.lower_Z
#print axioms HTRange.marked_range
#print axioms HTRange.range_fill
#print axioms HTRange.range_from_geometry

end HTRange
