import Orbit.VMassRebase
import Mathlib.Data.Finset.Preimage

/-! A finite propagation condition on the variable set of representatives. -/

noncomputable section
namespace HTOrbit.V.Trunc
open MeasureTheory Filter
open scoped Classical

/-- Initial segments of a countable set, allowing even an empty index type. -/
def stage (I : Type) [Countable I] (m : ℕ) : Finset I :=
  (Finset.range m).preimage (Countable.exists_injective_nat I).choose
    (Countable.exists_injective_nat I).choose_spec.injOn

theorem eventual_stage {I : Type} [Countable I] (i : I) :
    ∀ᶠ m in atTop, i ∈ stage I m := by
  simp only [stage, Finset.mem_preimage, Finset.mem_range]
  exact eventually_gt_atTop _

variable {G : Type} [Group G] [Countable G] (s : Space G)

def Link (m : ℕ) (x : s.X) (a b : s.O x) : Prop :=
  ∃ g ∈ stage G m, s.ρ x g a = b

theorem link_rep (m : ℕ) (x : s.X) (a b : G) :
    Link s m x (s.rep x a) (s.rep x b) ↔
      ∃ g ∈ stage G m, s.tie x (g * a) b := by
  unfold Link
  refine exists_congr fun g => and_congr_right fun _ => ?_
  change s.rep x (g * (s.rep x a).val) = s.rep x b ↔ _
  rw [s.rep_mul, s.rep_eq]

theorem link_meas (m : ℕ) (a b : G) :
    MeasurableSet {x | Link s m x (s.rep x a) (s.rep x b)} := by
  have e : {x | Link s m x (s.rep x a) (s.rep x b)} =
      ⋃ g ∈ (stage G m : Set G), {x | s.tie x (g*a) b} := by
    ext x
    simp only [Set.mem_ofPred_eq, link_rep, Set.mem_iUnion, Finset.mem_coe, exists_prop]
  rw [e]
  exact MeasurableSet.biUnion (stage G m).countable_toSet (fun g _ => s.tie_meas (g*a) b)

theorem link_reb (m : ℕ) (x : s.X) (h : G) (a b : s.O x) :
    Link s m (s.T h x) (s.reb x h a) (s.reb x h b) ↔ Link s m x a b := by
  unfold Link
  refine exists_congr fun g => and_congr_right fun _ => ?_
  rw [← s.reb_rho]
  exact (s.reb x h).injective.eq_iff

theorem eventual_link (x : s.X) (a b : s.O x) :
    ∀ᶠ m in atTop, Link s m x a b := by
  filter_upwards [eventual_stage (b.val * a.val⁻¹)] with m hm
  refine ⟨_, hm, ?_⟩
  change s.rep x (b.val * a.val⁻¹ * a.val) = b
  rw [inv_mul_cancel_right, s.rep_val]

end HTOrbit.V.Trunc
