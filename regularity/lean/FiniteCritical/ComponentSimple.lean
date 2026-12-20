import FiniteCritical.ComponentPerfect
import FiniteCritical.ComponentMove
import Mathlib.GroupTheory.Subgroup.Simple

/-!
# Simplicity by displacement

A nontrivial normal subgroup already contains every commutator, even
before using the local generation hypothesis. The two input supports
are placed in a common ball disjoint from its image by a nonidentity
element of the normal subgroup.
-/

noncomputable section
namespace Critical.Component

open Equiv Metric Set
open scoped commutatorElement

variable {G : Type*} [Group G]

theorem displaced_mem {N : Subgroup G} (hN : N.Normal) {a : G} (ha : a ∈ N)
    (x y : G) (h : Commute (a*x⁻¹*a⁻¹) y) : ⁅x,y⁆ ∈ N := by
  have hx : ⁅x,a⁆ ∈ N := N.mul_mem (hN.conj_mem a ha x) (N.inv_mem ha)
  rw [Word.displaced x y a h, commutatorElement_def (g₂:=y),mul_assoc ⁅x,a⁆ y, mul_assoc ⁅x,a⁆ _ y⁻¹]
  exact N.mul_mem hx (hN.conj_mem _ (N.inv_mem hx) y)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] {r : ℕ}

theorem commutator_le_normal (hr : 1 ≤ r) {N : Subgroup (component E r)}
    (hN : N.Normal) (hne : N ≠ ⊥) : commutator (component E r) ≤ N := by
  rw [Ne,Subgroup.eq_bot_iff_forall] at hne
  push Not at hne
  obtain ⟨a,ha,ha'⟩ := hne
  obtain ⟨v,ρ,hρ,hv,hd⟩ := exists_wandering ha'
  rw [commutator_def,Subgroup.commutator_le]
  intro x _ y _
  obtain ⟨R,hR⟩ := component_support x
  obtain ⟨S,hS⟩ := component_support y
  obtain ⟨k,hk⟩ := move_ball hr (max R S) hρ hv
  have hx := Calculus.conjugated_support hk
    (hR.mono (closedBall_subset_closedBall (le_max_left R S)))
  have hy := Calculus.conjugated_support hk
    (hS.mono (closedBall_subset_closedBall (le_max_right R S)))
  have h : Commute (a*(k*x*k⁻¹)⁻¹*a⁻¹) (k*y*k⁻¹) :=
    Subtype.ext (Word.displacer_commute hd hx hy).eq
  have he := displaced_mem hN ha _ _ h
  rw [← conjugate_commutatorElement] at he
  have hi := hN.conj_mem _ he k⁻¹
  simpa [mul_assoc] using hi

theorem simple (hr : 1 ≤ r) (gen : FixedLocal E r) : IsSimpleGroup (component E r) := by
  refine { toNontrivial := component_nontrivial hr,
           eq_bot_or_eq_top_of_normal := ?_ }
  intro N hN
  by_cases h : N = ⊥
  · exact Or.inl h
  · exact Or.inr (top_unique ((perfect hr gen).symm.trans_le (commutator_le_normal hr hN h)))

end Critical.Component
