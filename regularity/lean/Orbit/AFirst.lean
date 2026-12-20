import Orbit.ARieszDefs
import Mathlib.Data.Finset.Preimage

/-! Continuous masks selecting the first element of each tie class almost everywhere. -/
noncomputable section
namespace HTOrbit
open MeasureTheory

variable {G Y : Type} [Countable G] [TopologicalSpace Y] [MeasurableSpace Y]
  {μ : Measure Y} {d : Shape} {u : Ultrafilter ℕ}
  {U : G → C(Y, ℝ) → Weight d} {tie : Y → G → G → Prop}

theorem A_first (h : ATest μ tie u U) :
    ∃ first : G → C(Y, ℝ), ∀ᵐ y ∂μ,
      (∀ a, first a y = 0 ∨ first a y = 1) ∧
      (∀ a b, tie y a b → first a y ≠ 0 → first b y ≠ 0 → a = b) ∧
      (∀ a, ∃ b, tie y a b ∧ first b y = 1) := by
  classical
  obtain ⟨e, he⟩ := Countable.exists_injective_nat G
  let prior (a : G) := (Finset.range (e a)).preimage e he.injOn
  have mem (a b : G) : b ∈ prior a ↔ e b < e a :=
    Finset.mem_preimage.trans Finset.mem_range
  let first (a : G) : C(Y, ℝ) := ∏ b ∈ prior a, (1 - h.tag a b)
  refine ⟨first, ?_⟩
  have ht : ∀ᵐ y ∂μ, ∀ a b, (tie y a b → h.tag a b y = 1) ∧
      (¬tie y a b → h.tag a b y = 0) :=
    ae_all_iff.mpr fun a => ae_all_iff.mpr (h.tag_eq a)
  filter_upwards [h.equiv, ht] with y hy htag
  have zero {a b : G} (hab : tie y a b) (hlt : e b < e a) : first a y = 0 := by
    unfold first
    rw [ContinuousMap.prod_apply]
    apply Finset.prod_eq_zero ((mem a b).mpr hlt)
    simp only [ContinuousMap.sub_apply, ContinuousMap.one_apply, (htag a b).1 hab, sub_self]
  have one (a : G) (ha : ∀ b, e b < e a → ¬tie y a b) : first a y = 1 := by
    unfold first
    rw [ContinuousMap.prod_apply]
    apply Finset.prod_eq_one
    intro b hb
    simp only [ContinuousMap.sub_apply, ContinuousMap.one_apply,
      (htag a b).2 (ha b ((mem a b).mp hb)), sub_zero]
  refine ⟨?_, ?_, ?_⟩
  · intro a
    by_cases ha : ∃ b, e b < e a ∧ tie y a b
    · obtain ⟨b, hlt, hab⟩ := ha
      exact Or.inl (zero hab hlt)
    · exact Or.inr (one a fun b hlt hab => ha ⟨b, hlt, hab⟩)
  · intro a b hab ha hb
    exact he (le_antisymm (le_of_not_gt fun hlt => ha (zero hab hlt))
      (le_of_not_gt fun hlt => hb (zero (hy.symm hab) hlt)))
  · intro a
    have hex : ∃ n : ℕ, ∃ b, tie y a b ∧ e b = n := ⟨e a, a, hy.refl a, rfl⟩
    obtain ⟨b, hab, hb⟩ := Nat.find_spec hex
    refine ⟨b, hab, one b ?_⟩
    intro c hc hbc
    exact Nat.find_min hex (hc.trans_eq hb) ⟨c, hy.trans hab hbc, rfl⟩

end HTOrbit
