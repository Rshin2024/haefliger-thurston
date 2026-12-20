import FiniteCritical.LineCoordinates
import FiniteCritical.Perfectness

/-!
# The full compactly supported diffeomorphism group on ℝ

The projective spectral-gap premise is stated explicitly. The coordinate
change is a linear isometry, and membership in the compact-isotopy
component follows from straight interpolation, including inverse regularity.
-/

namespace Critical.Line

open Critical.Component

variable {r : ℕ}

/-- Transport perfectness through an abstract group equivalence. -/
theorem perfect_of_equiv {G H : Type*} [Group G] [Group H] (e : G ≃* H)
    (h : commutator H = ⊤) : commutator G = ⊤ := by
  let f := e.symm.toMonoidHom
  have hu : f.range = ⊤ := MonoidHom.range_eq_top.mpr e.symm.surjective
  have hm := map_commutator_eq H f
  rw [h, ← MonoidHom.range_eq_map, hu] at hm
  exact hm.symm

/-- Every positive finite integer order on the literal real line. -/
theorem perfect (gap : Perfectness.Gap (Fin 1)) (hr : 1 ≤ r) :
    commutator (compactGroup r) = ⊤ :=
  perfect_of_equiv (realEquiv hr) (Perfectness.perfect_component (Fin 1) gap hr)

theorem simple (gap : Perfectness.Gap (Fin 1)) (hr : 1 ≤ r) :
    IsSimpleGroup (compactGroup r) :=
  (realEquiv hr).isSimpleGroup_congr.mpr (Perfectness.simple (Fin 1) gap hr)

/-- Critical regularity on ℝ. The group consists of all compactly supported
C² diffeomorphisms, without a separate path or orientation assumption. -/
theorem critical (gap : Perfectness.Gap (Fin 1)) :
    commutator (compactGroup 2) = ⊤ ∧ IsSimpleGroup (compactGroup 2) :=
  ⟨perfect_of_equiv (realEquiv (by norm_num : 1 ≤ 2)) (Perfectness.line gap),
    simple gap (by norm_num)⟩

end Critical.Line
