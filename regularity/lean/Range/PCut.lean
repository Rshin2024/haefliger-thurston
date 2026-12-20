import Range.PChain
import Range.PAppend

/-! Compatibility of deletion with adjoining a final arrow. -/
namespace HTRange.Walk
variable {p B h : ℕ} {s : Shape p B}

private theorem cancel_via {x y x' y' : Shape p B} (ex : x = x') (ey : y = y')
    {a : Arrow s x} {b : Arrow s x'} {f : Arrow x y} {g : Arrow x' y'}
    (e : HEq a b) (c : HEq (a.trans f) (b.trans g)) : HEq f g := by
  subst x' y'
  have hab := eq_of_heq e
  subst b
  apply heq_of_eq
  apply Arrow.ext
  apply DFunLike.coe_injective
  funext i
  exact a.pos.injective (congrArg (fun k : Arrow s y => k.pos i) (eq_of_heq c))

/-- An arrow in a walk is determined by the two arrows from the fixed source. -/
private theorem cut_ext_via {α β : Walk s h} (ho : ∀ i, α.obj i = β.obj i)
    (hv : ∀ i, HEq (α.via i) (β.via i)) : α = β := by
  refine Walk.ext ho ?_ hv
  intro i j e
  apply cancel_via (ho i) (ho j) (hv i)
  rw [α.commute, β.commute]
  exact hv j

theorem cut_last (α : Walk s (h+1)) (i : Fin (h+1)) :
    (α.cut i.castSucc).last = α.last := by
  change α.obj (i.castSucc.succAbove (Fin.last h)) = _
  rw [Fin.succAbove_castSucc_of_le _ _ (Fin.le_last i)]
  rfl

private theorem cut_via_last (α : Walk s (h+1)) (i : Fin (h+1)) :
    HEq ((α.cut i.castSucc).via (Fin.last h)) (α.via (Fin.last (h+1))) := by
  change HEq (α.via (i.castSucc.succAbove (Fin.last h))) _
  rw [Fin.succAbove_castSucc_of_le _ _ (Fin.le_last i)]
  rfl

private theorem via_trans {x y u : Shape p B} (ex : x = y)
    {a : Arrow s x} {b : Arrow s y} {f : Arrow x u} {g : Arrow y u}
    (hv : HEq a b) (he : HEq f g) : HEq (a.trans f) (b.trans g) := by
  subst y
  rw [eq_of_heq hv, eq_of_heq he]

theorem cut_snoc_last (α : Walk s h) {u : Shape p B} (f : Arrow α.last u)
    (hf : u.dim < α.last.dim) : (α.snoc f hf).cut (Fin.last (h+1)) = α := by
  apply cut_ext_via
  · intro j
    change (α.snoc f hf).obj ((Fin.last (h+1)).succAbove j) = α.obj j
    rw [Fin.succAbove_last]
    exact α.snoc_obj_castSucc f hf j
  · intro j
    change HEq ((α.snoc f hf).via ((Fin.last (h+1)).succAbove j)) (α.via j)
    rw [Fin.succAbove_last]
    exact α.snoc_via_castSucc f hf j

theorem cut_snoc (α : Walk s (h+1)) {u : Shape p B} (f : Arrow α.last u)
    (hf : u.dim < α.last.dim) (i : Fin (h+1)) (g : Arrow (α.cut i.castSucc).last u)
    (hg : u.dim < (α.cut i.castSucc).last.dim) (he : HEq f g) :
    (α.snoc f hf).cut i.castSucc.castSucc = (α.cut i.castSucc).snoc g hg := by
  apply cut_ext_via
  · intro j
    change (α.snoc f hf).obj (i.castSucc.castSucc.succAbove j) = _
    cases j using Fin.lastCases with
    | last =>
      rw [Fin.succAbove_castSucc_of_le _ _ (Fin.le_last i.castSucc)]
      exact (α.snoc_last f hf).trans ((α.cut i.castSucc).snoc_last g hg).symm
    | cast j =>
      rw [Fin.castSucc_succAbove_castSucc]
      exact (α.snoc_obj_castSucc f hf _).trans
        ((α.cut i.castSucc).snoc_obj_castSucc g hg j).symm
  · intro j
    change HEq ((α.snoc f hf).via (i.castSucc.castSucc.succAbove j)) _
    cases j using Fin.lastCases with
    | last =>
      rw [Fin.succAbove_castSucc_of_le _ _ (Fin.le_last i.castSucc)]
      exact (α.snoc_via_last f hf).trans
        ((via_trans (α.cut_last i).symm (α.cut_via_last i).symm he).trans
          ((α.cut i.castSucc).snoc_via_last g hg).symm)
    | cast j =>
      rw [Fin.castSucc_succAbove_castSucc]
      exact (α.snoc_via_castSucc f hf _).trans
        ((α.cut i.castSucc).snoc_via_castSucc g hg j).symm

end HTRange.Walk
