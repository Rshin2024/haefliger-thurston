import Orbit.VIndex
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! Sums over the variable set of first representatives, read as sums on the group. -/

noncomputable section
namespace HTOrbit.V.Space
open MeasureTheory
open scoped ENNReal

variable {G : Type} [Group G] [Countable G] (s : Space G)

/-- Replace a sum in a varying fiber by a sum of measurable indicators on
a single countable index set. -/
theorem tsum_first {A : Type} [AddCommMonoid A] [TopologicalSpace A] [T2Space A]
    (f : ∀ x, s.O x → A) (x : s.X) :
    (∑' a, f x a) =
      ∑' g : G, {y | s.first y g}.indicator (fun y => f y (s.rep y g)) x := by
  classical
  calc
    (∑' a, f x a) = ∑' a : {g | s.first x g}, f x (s.rep x a.val) :=
      tsum_congr fun a => congrArg (f x) (s.rep_val x a).symm
    _ = ∑' g : G, {a | s.first x a}.indicator (fun a => f x (s.rep x a)) g :=
      tsum_subtype {a | s.first x a} (fun a => f x (s.rep x a))
    _ = _ := by
      apply tsum_congr
      intro g
      simp only [Set.indicator, Set.mem_ofPred_eq]

theorem meas_tsum (f : ∀ x, s.O x → ℝ≥0∞)
    (hm : ∀ a : G, Measurable (fun x => f x (s.rep x a))) :
    Measurable (fun x => ∑' a, f x a) := by
  simp_rw [s.tsum_first f]
  exact Measurable.tsum fun g => (hm g).indicator (s.first_meas g)

theorem meas_tsum_real (f : ∀ x, s.O x → ℝ)
    (hm : ∀ a : G, Measurable (fun x => f x (s.rep x a))) :
    Measurable (fun x => ∑' a, f x a) := by
  simp_rw [s.tsum_first f]
  exact Measurable.tsum fun g => (hm g).indicator (s.first_meas g)

end HTOrbit.V.Space
