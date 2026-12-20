import FiniteCritical.ComponentStraight
import FiniteCritical.WordDisplace

/-!
# Ambient conjugation and a displacer in the identity component

An arbitrary smooth compactly supported actor can conjugate the
component, without any assumption that it belongs to that component.
-/

noncomputable section
namespace Critical.Component

open Equiv Metric
open scoped unitInterval ContDiff commutatorElement

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {r : ℕ} {R : ℝ} {g f : Perm E}

omit [FiniteDimensional ℝ E] in
theorem const_actor (r : ℕ) (h : Actor R g) : Family r (fun _ : I => g) :=
  ⟨⟨R,fun _ => h.supp⟩,Jets.const (h.regular.of_le (by simp)),fun _ => h.back.of_le (by simp)⟩

theorem conj_mem_actor (hg : Actor R g) (hf : f ∈ component E r) :
    g*f*g⁻¹ ∈ component E r := by
  obtain ⟨p,h₀,h,rfl⟩ := (mem_component_iff _).mp hf
  apply (mem_component_iff _).mpr
  exact ⟨fun t => g*p t*g⁻¹,by simp [h₀],
    ((const_actor r hg).mul h).mul (const_actor r hg.inv),rfl⟩

theorem comm_mem_actor (hg : Actor R g) (hf : f ∈ component E r) :
    ⁅g,f⁆ ∈ component E r := by
  rw [commutatorElement_def]
  exact (component E r).mul_mem (conj_mem_actor hg hf) ((component E r).inv_mem hf)

variable [Nontrivial E]

theorem exists_displacer_component (r : ℕ) (hr : 1 ≤ r) (R : ℝ) (hR : 0 ≤ R) :
    ∃ T : Perm E, Actor (3*R+2) T ∧ T ∈ component E r ∧
      Disjoint (T '' closedBall (0:E) R) (closedBall (0:E) R) := by
  obtain ⟨v,hv⟩ := exists_norm_eq E (show 0 ≤ 2*R+1 by positivity)
  obtain ⟨K,hK,h⟩ := Word.travel_family r hR (show 2*R < ‖v‖ by linarith)
  obtain ⟨m,hm⟩ := exists_nat_gt K
  obtain ⟨t,ht,hsm,hs,_⟩ := h m hm.le
  have hm' := lt_of_le_of_lt (zero_le_one.trans hK) hm
  have hmem := small_mem hr hs ((div_lt_one hm').mpr hm)
  exact ⟨t^m,(Word.actor_pow hsm m).mono (by linarith),
    (component E r).pow_mem hmem m,ht.disjoint⟩

end Critical.Component
