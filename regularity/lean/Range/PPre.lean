import Range.PChild

/-! Precomposing a walk preserves its facet extensions. Deleting the
initial vertex of a one-step walk leaves exactly the facet arrow. -/
namespace HTRange.Walk
variable {p B h q : ℕ} {s t : Shape p B}

private theorem pre_via {u v : Shape p B} (f : Arrow t s) (e : u = v)
    {a : Arrow s u} {a' : Arrow s v} (ha : HEq a a') :
    HEq (f.trans a) (f.trans a') := by
  subst v
  rw [eq_of_heq ha]

private theorem id_heq {u v : Shape p B} (e : u = v) : HEq (Arrow.id u) (Arrow.id v) := by
  subst v
  rfl

theorem snoc_pre (α : Walk s h) {u : Shape p B} (g : Arrow α.last u)
    (d : u.dim < α.last.dim) (f : Arrow t s) :
    (α.pre f).snoc g d = (α.snoc g d).pre f := by
  apply Walk.ext
  · intro j
    cases j using Fin.lastCases with
    | last => exact ((α.pre f).snoc_last g d).trans (α.snoc_last g d).symm
    | cast j =>
      exact ((α.pre f).snoc_obj_castSucc g d j).trans (α.snoc_obj_castSucc g d j).symm
  · intro j k e
    cases j using Fin.lastCases with
    | last =>
      have hk := le_antisymm (Fin.le_last k) e
      subst k
      exact (heq_of_eq (((α.pre f).snoc g d).refl _)).trans
        ((id_heq (((α.pre f).snoc_last g d).trans (α.snoc_last g d).symm)).trans
          (heq_of_eq ((α.snoc g d).refl _).symm))
    | cast j =>
      cases k using Fin.lastCases with
      | last =>
        exact ((α.pre f).snoc_arrow_last g d j).trans (α.snoc_arrow_last g d j).symm
      | cast k =>
        exact ((α.pre f).snoc_arrow_castSucc g d j k e).trans
          (α.snoc_arrow_castSucc g d j k e).symm
  · intro j
    cases j using Fin.lastCases with
    | last =>
      exact ((α.pre f).snoc_via_last g d).trans
        ((heq_of_eq (Arrow.trans_assoc f (α.via (Fin.last h)) g)).trans
          (pre_via f (α.snoc_last g d) (α.snoc_via_last g d)).symm)
    | cast j =>
      exact ((α.pre f).snoc_via_castSucc g d j).trans
        (pre_via f (α.snoc_obj_castSucc g d j) (α.snoc_via_castSucc g d j)).symm

theorem child_pre (α : Walk s h) (b : 0 < B) (hq : α.last.dim = q+1)
    (i : Fin (q+2)) (f : Arrow t s) :
    (α.pre f).child b hq i = (α.child b hq i).pre f := by
  unfold child
  exact α.snoc_pre _ _ f

theorem start_jump (a : Cell p B (q+1)) (b : 0 < B) (i : Fin (q+2)) :
    (start a.val).jump b a.property i =
      (start (a.facet b i).val).pre (a.facetArrow b i) := by
  apply Walk.ext
  · intro j
    have hj : j = 0 := by omega
    subst j
    exact (start a.val).child_last b a.property i
  · intro j k e
    have hj : j = 0 := by omega
    have hk : k = 0 := by omega
    subst j
    subst k
    exact (heq_of_eq (((start a.val).jump b a.property i).refl 0)).trans
      (id_heq ((start a.val).child_last b a.property i))
  · intro j
    have hj : j = 0 := by omega
    subst j
    have d : q < a.val.dim := by rw [a.property]; omega
    exact ((start a.val).snoc_via_last (a.facetArrow b i) d).trans
      (heq_of_eq ((Arrow.id_trans (a.facetArrow b i)).trans
        (Arrow.trans_id (a.facetArrow b i)).symm))

end HTRange.Walk
