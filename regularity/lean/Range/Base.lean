import FiniteDirect.TransportStatement
import FiniteDirect.StripBasic
import FiniteCritical.ComponentSource
import TransportCore.PlaceComplexExact

/-! # The compactly supported continuous-parameter model for the strict range -/
noncomputable section
namespace HTRange
open FiniteOrderTools FiniteOrderTools.Placement.Linear
open FiniteTransport Critical.Component Critical.Shift

/-- Nonempty blocks will be required explicitly where they are needed.
A block has a list of based plots, possibly empty. -/
structure Marks where
  B : Type
  fin : Fintype B
  len : B → ℕ

attribute [instance] Marks.fin

/-- A based plot supported in a compact subset of the specified set. -/
abbrev XObj (n r : ℕ) (U : Set (E n)) (k : ℕ) :=
  {g : Critical.Component.Plot (E n) r k //
    ∃ L : Set (E n), IsCompact L ∧ L ⊆ U ∧ ∀ t, Supported L (g.val t)}

def Fill (L : Model) (p : ℕ) : Prop := Subsingleton (L.complex.H p)

def strip (M : Model) : Strip.Obj where
  simplex := M.obj
  pull u x := M.pull x u
  pull_id := M.identity
  pull_comp u v x := M.comp x u v

theorem strip_of_fill {M : Model} {p : ℕ}
    (h : ∀ j : ℕ, 0 < j → j ≤ p → Fill M j) : Strip.Acyclic (strip M) p := by
  intro j hj
  exact (M.exact_iff j).mpr (h (j+1) (Nat.succ_pos j) hj)

theorem fill_of_strip {M : Model} {p : ℕ} (h : Strip.Acyclic (strip M) p)
    (j : ℕ) (hj : 0 < j) (hj' : j ≤ p) : Fill M j := by
  obtain _ | j := j
  · omega
  exact (M.exact_iff j).mp (h j hj')

theorem fill_zero (M : Model) : Fill M 0 := by
  apply (M.complex.vanishes 0).mpr
  intro z hz
  have h : z ∈ M.grade 0 := hz.1
  rw [Model.grade_zero,AddSubgroup.mem_bot] at h
  subst z
  exact AddSubgroup.zero_mem _

end HTRange
