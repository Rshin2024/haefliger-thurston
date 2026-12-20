import Range.PAppend

/-! Skipping the penultimate vertex composes the last two face arrows. -/
namespace HTRange.Walk
variable {p B h : ℕ} {s : Shape p B}

private theorem cancel_via {u v u' v' : Shape p B}
    {a : Arrow s u} {b : Arrow s u'} {f : Arrow u v} {g : Arrow u' v'}
    (hu : u = u') (hv : v = v') (hab : HEq a b)
    (e : HEq (a.trans f) (b.trans g)) : HEq f g := by
  subst u' v'
  have h := eq_of_heq hab
  subst b
  apply heq_of_eq
  apply Arrow.ext
  apply DFunLike.coe_injective
  funext j
  exact a.pos.injective (congrArg (fun k : Arrow s v => k.pos j) (eq_of_heq e))

/-- The positions in the original source determine every intermediate arrow. -/
private theorem shortcut_ext {α β : Walk s h} (ho : ∀ i, α.obj i = β.obj i)
    (hv : ∀ i, HEq (α.via i) (β.via i)) : α = β := by
  refine Walk.ext ho (fun i j e => ?_) hv
  apply cancel_via (ho i) (ho j) (hv i)
  rw [α.commute i j e, β.commute i j e]
  exact hv j

private theorem compose_via {u u' v : Shape p B}
    {a : Arrow s u} {a' : Arrow s u'} {b : Arrow u v} {b' : Arrow u' v}
    (hu : u = u') (ha : HEq a a') (hb : HEq b b') :
    HEq (a.trans b) (a'.trans b') := by
  subst u'
  exact heq_of_eq (congrArg₂ Arrow.trans (eq_of_heq ha) (eq_of_heq hb))

private theorem cut_penultimate {α : Walk s (h+2)} {β : Walk s (h+1)}
    (ho : ∀ i : Fin (h+1), α.obj i.castSucc.castSucc = β.obj i.castSucc)
    (hl : α.last = β.last)
    (ha : ∀ i : Fin (h+1), HEq (α.via i.castSucc.castSucc) (β.via i.castSucc))
    (hv : HEq (α.via (Fin.last (h+2))) (β.via (Fin.last (h+1)))) :
    α.cut (Fin.last (h+1)).castSucc = β := by
  apply shortcut_ext
  · intro i
    change α.obj ((Fin.last (h+1)).castSucc.succAbove i) = β.obj i
    cases i using Fin.lastCases with
    | last =>
      rw [Fin.succAbove_castSucc_self, Fin.succ_last]
      exact hl
    | cast i =>
      rw [Fin.succAbove_castSucc_of_lt _ _ i.castSucc_lt_last]
      exact ho i
  · intro i
    change HEq (α.via ((Fin.last (h+1)).castSucc.succAbove i)) (β.via i)
    cases i using Fin.lastCases with
    | last =>
      rw [Fin.succAbove_castSucc_self, Fin.succ_last]
      exact hv
    | cast i =>
      rw [Fin.succAbove_castSucc_of_lt _ _ i.castSucc_lt_last]
      exact ha i

theorem snoc_congr (α : Walk s h) {u v : Shape p B}
    (f : Arrow α.last u) (hf : u.dim < α.last.dim)
    (g : Arrow α.last v) (hg : v.dim < α.last.dim)
    (e : u = v) (he : HEq f g) : α.snoc f hf = α.snoc g hg := by
  subst v
  have hfg := eq_of_heq he
  subst g
  rfl

/-- Omitting the middle of two successive descents retains their composite. -/
theorem shortcut (α : Walk s h) {u v : Shape p B}
    (f : Arrow α.last u) (hf : u.dim < α.last.dim)
    (g : Arrow (α.snoc f hf).last v) (hg : v.dim < (α.snoc f hf).last.dim)
    (g' : Arrow u v) (eg : HEq g g') (hv : v.dim < α.last.dim) :
    ((α.snoc f hf).snoc g hg).cut (Fin.last (h+1)).castSucc =
      α.snoc (f.trans g') hv := by
  apply cut_penultimate
  · intro i
    rw [snoc_obj_castSucc, snoc_obj_castSucc, snoc_obj_castSucc]
  · exact ((α.snoc f hf).snoc_last g hg).trans (α.snoc_last (f.trans g') hv).symm
  · intro i
    exact ((α.snoc f hf).snoc_via_castSucc g hg i.castSucc).trans
      ((α.snoc_via_castSucc f hf i).trans (α.snoc_via_castSucc (f.trans g') hv i).symm)
  · refine ((α.snoc f hf).snoc_via_last g hg).trans ?_
    refine (compose_via (α.snoc_last f hf) (α.snoc_via_last f hf) eg).trans ?_
    rw [Arrow.trans_assoc]
    exact (α.snoc_via_last (f.trans g') hv).symm

end HTRange.Walk
