import Range.RGTransferBase
import Range.RReadWord

/-! Reverse maps compose on arbitrary nested subcells. The two presentations
of a subcell have propositionally equal carriers, so the linear maps are
compared by heterogeneous equality. -/
noncomputable section
namespace HTRange.R
open FiniteTransport FiniteOrderTools.Placement.Linear

variable {p n r B k m l : ℕ} {ρ : ℝ} {D : Geo.ArrowData p n r B}
  {W : Shape p B → Set (Set (E n))}
  {A : AtomSystem D.K W (fun {_ _} a => (D.chart a).f ())}
  (L : Geo.Local D A ρ) (M : Marks)

private def nestedMask (c : SmallCell p B ρ k) (z : SmallCell p B ρ l)
    (a : Arrow c.first z.first) : Prop :=
  ∀ s, (L.P z).region ((A.refines a).imageMask s) =
    (L.P z).region ((A.refines a).imageMask Set.univ) ∩ (L.P c).region s

private theorem nested_transfer_comp (c : SmallCell p B ρ k) (y : SmallCell p B ρ m)
    (z z' : SmallCell p B ρ l)
    (a : Arrow c.first y.first) (b : Arrow y.first z.first) (t : Arrow c.first z'.first)
    (hz : z = z') (ht : HEq (a.trans b) t)
    (ha : nestedMask L c y a) (hb : nestedMask L y z b) (hc : nestedMask L c z' t) :
    HEq (((Partition.transfer r M (L.P c) (L.P y) (A.refines a).imageMask ha).comp
      (Partition.transfer r M (L.P y) (L.P z) (A.refines b).imageMask hb)).linear)
      (Partition.transfer r M (L.P c) (L.P z') (A.refines t).imageMask hc).linear := by
  subst z'
  have h : a.trans b = t := eq_of_heq ht
  subst t
  have he := (A.refines a).imageMask_comp (A.refines b) (A.refines (a.trans b))
    (fun x hx => D.trans a b x hx) Set.univ
  apply heq_of_eq
  exact congrArg (fun f : Model.Map (Z n r M (L.V z)) (Z n r M (L.V c)) => f.linear)
    (Partition.transfer_comp_of r M (L.P c) (L.P y) (L.P z)
      (A.refines a).imageMask (A.refines b).imageMask ha hb
      (A.refines (a.trans b)).imageMask hc he)

/-- The composite selects exactly the image of the parent atoms in the grandchild. -/
theorem revG_comp (c : SmallCell p B ρ k) (e : Fin (m+1) ↪o Fin (k+1))
    (f : Fin (l+1) ↪o Fin (m+1)) :
    HEq ((revG L M c e).comp (revG L M (c.sub e) f)).linear
      (revG L M c (f.trans e)).linear :=
  nested_transfer_comp L M c (c.sub e) ((c.sub e).sub f) (c.sub (f.trans e))
    (c.arrow e) ((c.sub e).arrow f) (c.arrow (f.trans e))
    (c.sub_trans e f) (c.arrow_trans e f)
    (revG_regions L c e) (revG_regions L (c.sub e) f) (revG_regions L c (f.trans e))

private theorem revG_congr (c : SmallCell p B ρ k) {e f : Fin (m+1) ↪o Fin (k+1)}
    (h : e = f) : HEq (revG L M c e).linear (revG L M c f).linear := by
  subst f
  rfl

/-- Ordered double deletions with equal vertex maps induce equal reverse maps. -/
theorem revG_diamond (c : SmallCell p B ρ (k+2)) (i a : Fin (k+3)) (j b : Fin (k+2))
    (h : i.succAbove ∘ j.succAbove = a.succAbove ∘ b.succAbove) :
    HEq ((revG L M c i.succAboveOrderEmb).comp
      (revG L M (c.face i) j.succAboveOrderEmb)).linear
      ((revG L M c a.succAboveOrderEmb).comp
        (revG L M (c.face a) b.succAboveOrderEmb)).linear := by
  have he : j.succAboveOrderEmb.trans i.succAboveOrderEmb =
      b.succAboveOrderEmb.trans a.succAboveOrderEmb :=
    DFunLike.ext _ _ (fun t => congrFun h t)
  exact (revG_comp L M c i.succAboveOrderEmb j.succAboveOrderEmb).trans
    ((revG_congr L M c he).trans
      (revG_comp L M c a.succAboveOrderEmb b.succAboveOrderEmb).symm)

end HTRange.R
