import Gap.Answer
import Mathlib.Algebra.Group.Subgroup.Pointwise

/-! # Statements directly in terms of compact support and derivatives -/
noncomputable section
namespace FinitePerfect
open Equiv Critical

theorem literal (r : ℕ) (hr : 1 ≤ r) :
    ∃ G : Subgroup (Perm ℝ),
      (∀ f : Perm ℝ, f ∈ G ↔ HasCompactSupport ((f : ℝ → ℝ) - id) ∧
        ContDiff ℝ r (f : ℝ → ℝ) ∧ ContDiff ℝ r (f.symm : ℝ → ℝ)) ∧
      commutator G = ⊤ ∧ IsSimpleGroup G :=
  ⟨Line.compactGroup r,fun _ => Line.mem_iff,full_line r hr⟩

private theorem word_of_mem {G : Type} [Group G] (x : G) (hx : x ∈ commutator G) :
    ∃ L : List (G × G), Word.eval L = x := by
  rw [commutator_eq_closure] at hx
  induction hx using Subgroup.closure_induction_left with
  | one => exact ⟨[], rfl⟩
  | mul_left a ha b _ hb =>
    obtain ⟨u,v,rfl⟩ := mem_commutatorSet_iff.mp ha
    obtain ⟨L,rfl⟩ := hb
    exact ⟨(u,v)::L,Word.eval_cons _ _⟩
  | inv_mul_cancel a ha b _ hb =>
    obtain ⟨u,v,rfl⟩ := mem_commutatorSet_iff.mp ha
    obtain ⟨L,rfl⟩ := hb
    rw [commutatorElement_inv]
    exact ⟨(v,u)::L,Word.eval_cons _ _⟩

theorem factor_line (f : Perm ℝ) (hs : HasCompactSupport ((f : ℝ → ℝ) - id))
    (hf : ContDiff ℝ 2 (f : ℝ → ℝ)) (hi : ContDiff ℝ 2 (f.symm : ℝ → ℝ)) :
    ∃ L : List (Perm ℝ × Perm ℝ),
      (L.map fun p => p.1 * p.2 * p.1⁻¹ * p.2⁻¹).prod = f ∧
      ∀ p ∈ L, ∀ h ∈ [p.1,p.2], HasCompactSupport ((h : ℝ → ℝ) - id) ∧
        ContDiff ℝ 2 (h : ℝ → ℝ) ∧ ContDiff ℝ 2 (h.symm : ℝ → ℝ) := by
  let F : Line.compactGroup 2 := ⟨f,Line.mem_iff.mpr ⟨hs,hf,hi⟩⟩
  have h : F ∈ commutator (Line.compactGroup 2) := by
    rw [C2_line.1]
    exact Subgroup.mem_top F
  obtain ⟨L,he⟩ := word_of_mem F h
  let j := (Line.compactGroup 2).subtype
  refine ⟨L.map fun p => (j p.1,j p.2), ?_, ?_⟩
  · change Word.eval (L.map fun p => (j p.1,j p.2)) = j F
    rw [← Component.map_eval,he]
  · intro p hp z hz
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp hp
    apply Line.mem_iff.mp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl
    · exact w.1.property
    · exact w.2.property

#print axioms literal
#print axioms factor_line

end FinitePerfect
