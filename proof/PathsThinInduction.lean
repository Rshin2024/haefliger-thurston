import PathsThinPrior

/-!
# One finite-tail comparison suffices for the simultaneous induction

The comparison is needed only over the natural numbers and for a
first block with one specified real coordinate. Both restrictions
are removed by concrete retractions.
-/

noncomputable section
namespace HaefligerThurston.Paths.Array
open ThinArray AffinePlot Filter Set
open Placement.Linear Placement.Linear.Model
open scoped Classical

variable {I J D P : Type} {a : Weight I} {b : Weight J} {n p : ℕ}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
open Module

def TailComparison (p : ℕ) : Prop :=
  ∀ (D P : Type) [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P], p≤finrank ℝ ((ℝ × D) × P) →
    ∀ (a : Weight ℕ) (z : (family a (ℝ × D) P).complex.cycles p),
      ∃ N, (restrict a (ℝ × D) P N).chain.map p
        ((family a (ℝ × D) P).complex.cls p z)=0

theorem Prior.complete (h : Prior (p+1)) (ho : Ordinary (p+1))
    (t : TailComparison (p+1)) : Range (p+1) := by
  apply full
  intro D P _ _ _ _ _ _ d a
  exact tails (h.thin d a) (ho _ d) (t D P d a)

theorem Prior.advance (h : Prior (p+1)) (ho : Ordinary (p+1))
    (t : TailComparison (p+1)) : Prior (p+2) :=
  h.extend ho (h.complete ho t)

theorem induction
    (ho : ∀ p, 0<p → Prior (p+1) → Ordinary (p+1))
    (t : ∀ p, 0<p → Prior (p+1) → Ordinary (p+1) → TailComparison (p+1)) (n : ℕ) :
    Prior (n+2) := by
  induction n with
  | zero => exact start
  | succ n ih =>
    have o := ho (n+1) (Nat.succ_pos _) ih
    exact ih.advance o (t _ (Nat.succ_pos _) ih o)

theorem both
    (ho : ∀ p, 0<p → Prior (p+1) → Ordinary (p+1))
    (t : ∀ p, 0<p → Prior (p+1) → Ordinary (p+1) → TailComparison (p+1)) (n : ℕ) :
    Ordinary (n+1) ∧ Range (n+1) :=
  let h := induction ho t n
  ⟨h.usual _ (Nat.succ_pos _) (Nat.lt_succ_self _),
    h.arrays _ (Nat.succ_pos _) (Nat.lt_succ_self _)⟩

end HaefligerThurston.Paths.Array
