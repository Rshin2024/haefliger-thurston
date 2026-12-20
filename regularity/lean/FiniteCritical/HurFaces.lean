import FiniteCritical.HurBasic

/-! Closed faces of real simplices, expressed as coordinate hyperplanes. -/
noncomputable section
namespace FiniteOrderTools.Hur
open scoped Topology unitInterval
variable {k : ℕ}

@[simp] lemma insert_zero (i : Fin (k+2)) (t : S k) : (insert i t).val i = 0 := by
  change FunOnFinite.linearMap ℝ ℝ i.succAbove t.val i = 0
  simp [FunOnFinite.linearMap_apply_apply]

@[simp] lemma insert_other (i : Fin (k+2)) (t : S k) (j : Fin (k+1)) :
    (insert i t).val (i.succAbove j) = t.val j := by
  change FunOnFinite.linearMap ℝ ℝ i.succAbove t.val (i.succAbove j) = _
  simp [FunOnFinite.linearMap_apply_apply,Finset.sum_filter]

lemma insert_injective (i : Fin (k+2)) : Function.Injective (insert i) := by
  intro s t h
  apply Subtype.ext
  funext j
  simpa using congrArg (fun v : S (k+1) => v.val (i.succAbove j)) h

lemma insert_of_zero (i : Fin (k+2)) (t : S (k+1)) (h : t.val i = 0) :
    ∃ u, insert i u = t := by
  have he := t.property.2
  rw [Fin.sum_univ_succAbove _ i,h,zero_add] at he
  refine ⟨⟨fun j => t.val (i.succAbove j),fun j => t.property.1 _,he⟩,?_⟩
  apply Subtype.ext
  funext j
  cases j using Fin.succAboveCases i
  · rw [insert_zero,h]
  · rw [insert_other]

lemma rim_insert {t : S (k+1)} (h : Rim t) :
    ∃ i u, insert i u = t := by
  obtain ⟨i,hi⟩ := h
  exact ⟨i,insert_of_zero i t hi⟩

lemma rim_other {i j : Fin (k+2)} {t : S k}
    (h : (insert i t).val j = 0) (hne : j ≠ i) : Rim t := by
  obtain ⟨v,rfl⟩ := Fin.exists_succAbove_eq hne
  rw [insert_other] at h
  exact ⟨v,h⟩

lemma rim_empty (t : S 0) : ¬Rim t := by
  rintro ⟨i,hi⟩
  let _ : Unique (Fin (0+1)) := ⟨⟨i⟩,by intro j; change j = i; apply Fin.ext; omega⟩
  exact one_ne_zero ((stdSimplex.eq_one_of_unique t i).symm.trans hi)

lemma insert_swap (i : Fin (k+3)) (j : Fin (k+2)) (t : S k) :
    insert (i.succAbove j) (insert (j.predAbove i) t) = insert i (insert j t) := by
  change stdSimplex.map _ (stdSimplex.map _ t) = stdSimplex.map _ (stdSimplex.map _ t)
  rw [stdSimplex.map_comp_apply,stdSimplex.map_comp_apply]
  exact congrArg (fun a => stdSimplex.map a t)
    (funext (Fin.succAbove_succAbove_succAbove_predAbove i j))

end FiniteOrderTools.Hur
