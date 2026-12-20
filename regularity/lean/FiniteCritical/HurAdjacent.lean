import FiniteCritical.HurFaces

/-!
# Repeating two adjacent faces of a based simplex

Collapse the adjacent vertices by the elementary codegeneracy.
Both sections give the original simplex. Every other face misses one
coordinate of the target simplex, so the based condition applies.
-/

noncomputable section
namespace FiniteOrderTools.Hur

variable {k : ℕ}

private lemma other_preimage (i : Fin (k+1)) {j x : Fin (k+2)}
    (h : ¬(j = i.castSucc ∨ j = i.succ)) (e : i.predAbove x = i.predAbove j) : x = j := by
  have a : j ≠ i.castSucc := fun u => h (Or.inl u)
  have b : j ≠ i.succ := fun u => h (Or.inr u)
  by_cases q : x = i.castSucc
  · have d : x ≠ i.succ := by rw [q];exact Fin.castSucc_lt_succ.ne
    exact (Fin.succ_succAbove_predAbove d).symm.trans
      ((congrArg i.succ.succAbove e).trans (Fin.succ_succAbove_predAbove b))
  exact (Fin.succAbove_predAbove q).symm.trans
    ((congrArg i.castSucc.succAbove e).trans (Fin.succAbove_predAbove a))

private lemma collapse_section (i : Fin (k+1)) {j : Fin (k+2)}
    (h : j = i.castSucc ∨ j = i.succ) (t : S k) :
    stdSimplex.map i.predAbove (insert j t) = t := by
  change stdSimplex.map _ (stdSimplex.map j.succAbove t) = _
  rw [stdSimplex.map_comp_apply]
  have e : i.predAbove ∘ j.succAbove = id := by
    funext l
    rcases h with rfl|rfl
    · exact Fin.predAbove_succAbove _ _
    exact Fin.succAbove_right_injective (p:=i.succ)
      (Fin.succ_succAbove_predAbove (Fin.succAbove_ne _ _))
  rw [e,stdSimplex.map_id_apply]

lemma adjacent {Y : Type} [TopologicalSpace Y] {y : Y} (i : Fin (k+1))
    {f : C(S k,Y)} (hf : Based y f) :
    ∃ g : C(S (k+1),Y), ∀ j : Fin (k+2),
      face j g = if j = i.castSucc ∨ j = i.succ then f else ContinuousMap.const _ y := by
  let d : C(S (k+1),S k) := ⟨stdSimplex.map i.predAbove,stdSimplex.continuous_map _⟩
  refine ⟨f.comp d,?_⟩
  intro j
  split
  · rename_i h
    exact ContinuousMap.ext fun t => congrArg f (collapse_section i h t)
  rename_i h
  apply ContinuousMap.ext
  intro t
  apply hf
  refine ⟨i.predAbove j,?_⟩
  change FunOnFinite.linearMap ℝ ℝ i.predAbove (insert j t).val (i.predAbove j) = 0
  rw [FunOnFinite.linearMap_apply_apply]
  apply Finset.sum_eq_zero
  intro l hl
  have e := other_preimage i h (Finset.mem_filter.mp hl).2
  rw [e,insert_zero]

end FiniteOrderTools.Hur
