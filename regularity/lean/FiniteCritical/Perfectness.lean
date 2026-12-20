import FiniteCritical.CriticalLocal
import FiniteCritical.ProofClaims
import FiniteCritical.ComponentSimple
import FiniteCritical.SpectralUnitary

/-!
# The perfectness theorem in every positive finite integer regularity

There is one explicitly quantified external input, the restricted spectral
gap of the symmetric projective half-density averages. The algebraic and
analytic reduction uses this input twice. Neither a foliation theorem nor
continuity of an algebraic abelianization is used.
-/
noncomputable section
namespace Critical.Perfectness

open MeasureTheory Spectral Component

variable (I : Type) [Fintype I] [Nonempty I]
abbrev Space (I : Type) [Fintype I] := EuclideanSpace ℝ I

/-- This hypothesis is independent of the differentiability order. -/
def Gap (I : Type) [Fintype I] : Prop :=
  MatGroup.CorollaryC (volume : Measure (Space I))

variable {r : ℕ} {R : ℝ}

/-- The local theorem and the two-small-entries corollary, with the
prescribed enlarged support, smooth first entries and compact isotopies. -/
theorem local_theorem (gap : Gap I) (hr : 1 ≤ r) (hR : 1 < R) :
    LocalClaim (Space I) r R :=
  ((local_of_corollaryC I hr gap).indexed hr hR).claim hr hR

/-- The compact-isotopy component is equal to its abstract commutator subgroup. -/
theorem perfect_component (gap : Gap I) (hr : 1 ≤ r) :
    commutator (component (Space I) r) = ⊤ :=
  Component.perfect hr (local_of_corollaryC I hr gap)

/-- Simplicity follows by displacing a ball. The order is arbitrary. -/
theorem simple (gap : Gap I) (hr : 1 ≤ r) :
    IsSimpleGroup (component (Space I) r) :=
  Component.simple hr (local_of_corollaryC I hr gap)

/-- Compactly supported paths modulo homotopies relative to the endpoints
also have trivial abelianization. -/
theorem perfect_path (gap : Gap I) (hr : 1 ≤ r) :
    commutator (PathGroup (Space I) r) = ⊤ :=
  Component.path_perfect hr (local_of_corollaryC I hr gap)

/-- The critical case r = n + 1, including n = 1. -/
theorem critical (n : ℕ) [NeZero n] (gap : Gap (Fin n)) :
    commutator (component (Space (Fin n)) (n+1)) = ⊤ ∧
    commutator (PathGroup (Space (Fin n)) (n+1)) = ⊤ :=
  ⟨perfect_component _ gap (Nat.succ_pos _),perfect_path _ gap (Nat.succ_pos _)⟩

theorem line (gap : Gap (Fin 1)) :
    commutator (component (Space (Fin 1)) 2) = ⊤ :=
  (critical 1 gap).1

end Critical.Perfectness
