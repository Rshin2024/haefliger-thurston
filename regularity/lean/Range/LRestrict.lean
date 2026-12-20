import Range.LData
import Range.BRestrict

/-!
# Moving chart actions and clopen restriction

The initial chart decides membership of a source point in the selected
target piece. If a restricted source is first extended by the identity,
moving it on the larger carrier can still move the common base outside
that piece. The marked differences there are trivial, so the resulting
exterior class agrees with the class obtained by restricting the output.
-/

noncomputable section
namespace HTRange.Local

open FiniteTransport Critical.Component

variable {n r k : ℕ} {M : Marks} {U V W W' : Set (E n)}
    {F : Δ k → E n → E n} {x : YObj n r M U k} {y : YObj n r M V k}

theorem Acts.restrict (h : Acts F x y) (s : Split U W) (s' : Split V W')
    (hs : ∀ a ∈ U, F (origin k) a ∈ W' ↔ a ∈ W) :
    Acts F (x.restrict s) (y.restrict s') := by
  constructor
  · intro t a ha
    have hb := (hs a (s.sub ha)).mpr ha
    rw [YObj.restrict_base,YObj.restrict_base,XObj.restrict_in _ s' t hb,
      XObj.restrict_in _ s t ha]
    exact h.base t a (s.sub ha)
  · intro i l t a ha
    have hb := (hs a (s.sub ha)).mpr ha
    rw [YObj.restrict_entry,YObj.restrict_entry,XObj.restrict_in _ s' t hb,
      XObj.restrict_in _ s t ha]
    exact h.entry i l t a (s.sub ha)
  · intro i l t b hb
    rw [YObj.restrict_entry,YObj.restrict_base]
    by_cases hw : b ∈ W'
    · have hout : b ∉ F (origin k) '' U := by
        rintro ⟨a,ha,rfl⟩
        exact hb ⟨a,(hs a ha).mp hw,rfl⟩
      rw [XObj.restrict_in _ s' t hw,XObj.restrict_in _ s' t hw]
      exact h.off i l t b hout
    rw [XObj.restrict_out _ s' t hw,XObj.restrict_out _ s' t hw]

/-- Outside the initial image of the retained piece, input components
coincide. The common value after a moving chart need not equal the point. -/
private theorem shrink_source (s : Split U W) {z : YObj n r M V k}
    (hz : Acts F ((x.restrict s).incl s.sub) z) :
    Acts F (x.restrict s) z := by
  refine ⟨fun t a ha => hz.base t a (s.sub ha),
    fun i l t a ha => hz.entry i l t a (s.sub ha),?_⟩
  intro i l t b hb
  by_cases hu : b ∈ F (origin k) '' U
  · obtain ⟨a,ha,rfl⟩ := hu
    have hw : a ∉ W := fun e => hb ⟨a,e,rfl⟩
    rw [hz.entry i l t a ha,hz.base t a ha]
    change F t (((x.entry i l).restrict s).val.val t a) =
      F t ((x.base.restrict s).val.val t a)
    rw [XObj.restrict_out _ s t hw,XObj.restrict_out _ s t hw]
  exact hz.off i l t b hu

/-- A marked difference calculated in the target uses the initial chart
on both ends. Its source value is still in the carrier. -/
private theorem mark_image (h : Acts F x y) (i : M.B) (l : Fin (M.len i))
    (t : Δ k) {a : E n} (ha : a ∈ U) :
    y.w i l t (F (origin k) a) = F (origin k) (x.w i l t a) := by
  obtain ⟨_,_,hk,hk'⟩ := x.base.property
  obtain ⟨_,_,he,he'⟩ := (x.entry i l).property
  have hw : x.w i l t a ∈ U :=
    ((hk' t).mono hk).inv.maps (((he' t).mono he).maps ha)
  apply (y.base.val.val t).injective
  rw [YObj.w_apply,h.entry i l t a ha,h.base t _ hw,YObj.w_apply]

private theorem mark_outside (h : Acts F x y) (i : M.B) (l : Fin (M.len i))
    (t : Δ k) {b : E n} (hb : b ∉ F (origin k) '' U) :
    y.w i l t b = b := by
  apply (y.base.val.val t).injective
  rw [YObj.w_apply,h.off i l t b hb]

theorem Acts.keep_eq (h : Acts F x y) (s : Split U W) (s' : Split V W')
    (hs : ∀ a ∈ U, F (origin k) a ∈ W' ↔ a ∈ W)
    {z : YObj n r M V k} (hz : Acts F ((x.restrict s).incl s.sub) z) :
    z.cls = ((y.restrict s').incl s'.sub).cls := by
  have h₁ := shrink_source s hz
  have h₂ := h.restrict s s' hs
  apply YObj.cls_eq.mpr
  constructor
  · intro i l t
    apply Equiv.ext
    intro b
    change z.w i l t b = (y.restrict s').w i l t b
    by_cases hb : b ∈ F (origin k) '' W
    · obtain ⟨a,ha,rfl⟩ := hb
      exact (mark_image h₁ i l t ha).trans (mark_image h₂ i l t ha).symm
    exact (mark_outside h₁ i l t hb).trans (mark_outside h₂ i l t hb).symm
  · intro t b hb
    have hu : b ∈ F (origin k) '' W := by
      obtain ⟨i,l,t',hne⟩ := hb
      by_contra hout
      exact hne (h₁.off i l t' b hout)
    obtain ⟨a,ha,rfl⟩ := hu
    exact (h₁.base t a ha).trans (h₂.base t a ha).symm

end HTRange.Local
