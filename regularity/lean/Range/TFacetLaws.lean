import Range.TFacet

/-! # The two orders of deletion agree, including their arrows -/

noncomputable section
namespace HTRange.Cell

variable {p B k : ℕ}

/-- Equal position lists recover both the target cell and the shift by normalization. -/
private theorem compare_arrows (hB : 0 < B) {s : Shape p B} {t u : Cell p B k}
    (f : Arrow s t.val) (g : Arrow s u.val)
    (hp : ∀ v : Fin (k+1),
      f.pos (Fin.cast (congrArg Nat.succ t.property.symm) v) =
      g.pos (Fin.cast (congrArg Nat.succ u.property.symm) v)) :
    t = u ∧ HEq f g := by
  have e : (fun v => join B f.w (t.V v)) = fun v => join B g.w (u.V v) := by
    funext v
    unfold V
    rw [← f.eqn, ← g.eqn, hp v]
  have hw := congrArg (anchor B) e
  rw [anchor_join hB, anchor_join hB, t.normal, u.normal, join_zero, join_zero] at hw
  have htu : t = u := by
    apply V_injective
    funext v
    apply join_left_cancel B f.w
    exact (congrFun e v).trans (congrArg (fun w => join B w (u.V v)) hw.symm)
  refine ⟨htu, ?_⟩
  subst u
  have hpos : f.pos = g.pos := by
    apply DFunLike.coe_injective
    funext v
    simpa using hp (Fin.cast (congrArg Nat.succ t.property) v)
  rcases f with ⟨x, a, ex⟩
  rcases g with ⟨y, b, ey⟩
  change x = y at hpos
  change a = b at hw
  subst y
  subst b
  rfl

variable (s : Cell p B (k+2)) (hB : 0 < B) (i j : Fin (k+2)) (h : i ≤ j)

include h in
private theorem deletion_data :
    (s.facet hB j.succ).facet hB i = (s.facet hB i.castSucc).facet hB j ∧
    HEq ((s.facetArrow hB j.succ).trans ((s.facet hB j.succ).facetArrow hB i))
      ((s.facetArrow hB i.castSucc).trans ((s.facet hB i.castSucc).facetArrow hB j)) := by
  apply compare_arrows hB
  intro v
  have e := Fin.succAbove_succAbove_succAbove_predAbove j.succ i v
  rw [Fin.succAbove_succ_of_le _ _ h, Fin.predAbove_succ_of_le _ _ h] at e
  exact congrArg (Fin.cast (congrArg Nat.succ s.property.symm)) e.symm

include h in
theorem facet_facet :
    (s.facet hB j.succ).facet hB i = (s.facet hB i.castSucc).facet hB j :=
  (deletion_data s hB i j h).1

include h in
theorem facetArrow_facetArrow :
    HEq ((s.facetArrow hB j.succ).trans ((s.facet hB j.succ).facetArrow hB i))
      ((s.facetArrow hB i.castSucc).trans ((s.facet hB i.castSucc).facetArrow hB j)) :=
  (deletion_data s hB i j h).2

end HTRange.Cell
