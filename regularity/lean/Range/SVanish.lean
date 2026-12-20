import Range.SBundle
import Range.BRestrict
import Range.TSlots

/-! Cancellation on a clopen piece whose occupied labels omit one common vertex. -/
noncomputable section
namespace HTRange.S
open FiniteTransport
open FiniteOrderTools.Placement.Linear

variable {n r p B k : ℕ} {M : Marks} {g : Grid p n (r-1) B}

/-- Agreement on every slot meeting a given part implies equality of the
    restricted representatives, including at points off all slots. -/
theorem placed_restrict_eq {D : Set (Addr p)} {A : Set (E n)} (hA : Split (g.K D) A)
    {f f' : D → XObj n r Set.univ k} {u v : XObj n r (g.K D) k}
    (hu : g.PlacesX D f u) (hv : g.PlacesX D f' v)
    (he : ∀ a : D, ¬Disjoint (g.slot a.val) A → f a = f' a) :
    u.restrict hA = v.restrict hA := by
  apply XObj.ext
  intro s
  apply Equiv.ext
  intro x
  by_cases hx : x ∈ A
  · rw [u.restrict_in hA s hx, v.restrict_in hA s hx]
    by_cases hm : ∃ a : D, x ∈ g.slot a.val
    · obtain ⟨a,ha⟩ := hm
      have hfa := he a (fun hd => Set.disjoint_left.mp hd ha hx)
      obtain ⟨y,hy,rfl⟩ := g.exists_chart a.val ha
      rw [hu.chart a s y hy, hv.chart a s y hy, hfa]
    · have hout (a : D) : x ∉ g.slot a.val := fun h => hm ⟨a,h⟩
      rw [hu.off s x hout, hv.off s x hout]
  · rw [u.restrict_out hA s hx, v.restrict_out hA s hx]

theorem placed_marked_restrict_eq {D : Set (Addr p)} {A : Set (E n)} (hA : Split (g.K D) A)
    {f f' : D → YObj n r M Set.univ k} {u v : YObj n r M (g.K D) k}
    (hu : g.Places D f u) (hv : g.Places D f' v)
    (he : ∀ a : D, ¬Disjoint (g.slot a.val) A → f a = f' a) :
    u.restrict hA = v.restrict hA := by
  refine YObj.ext (placed_restrict_eq hA hu.base hv.base ?_) ?_
  · exact fun a h => congrArg YObj.base (he a h)
  · intro i l
    exact placed_restrict_eq hA (hu.entry i l) (hv.entry i l)
      (fun a h => congrArg (fun q => q.entry i l) (he a h))

/-- The whole family factors through a single proper vertex restriction. -/
theorem Bundle.label_vanish {z : Seeds n r p M} (b : Bundle g z) (hp : 0 < p)
    (hz : Moore (Y n r M Set.univ) z) (t : Cell p B k)
    {A : Set (E n)} (hA : Split (g.K t.val.slots) A) (c : Fin (p+1))
    (miss : ∀ a ∈ t.val.slots, ¬Disjoint (g.slot a) A →
      ∀ i, (point B (join B a (t.V i))).val c = 0) :
    (zKeep n r M hA).linear (b.label t) = 0 := by
  obtain ⟨j,hj⟩ : ∃ j : Fin (p+1), j ≠ c := by
    by_cases hc : c = 0
    · refine ⟨⟨1, by omega⟩, ?_⟩
      rw [hc]
      exact fun h => by simpa using congrArg Fin.val h
    · exact ⟨0, Ne.symm hc⟩
  simp only [Bundle.label, map_sum, map_zsmul]
  refine hz.support_sum_eq_zero (sideMap c j) (sideMap_miss c j hj)
    (fun x => (zKeep n r M hA).linear (Model.red (M := Z n r M (g.K t.val.slots))
      (n := k) (b.u t x).cls)) ?_
  intro x y hxy
  have he : (b.u t x).restrict hA = (b.u t y).restrict hA := by
    refine placed_marked_restrict_eq hA (b.places t x) (b.places t y) ?_
    intro a ha
    exact readAt_side B t.V a.val c (miss a.val a.property ha)
      (sideMap c j) (sideMap_fix c j) hxy
  refine ((zKeep n r M hA).linear_red (n := k) (b.u t x).cls).trans ?_
  refine Eq.trans ?_ ((zKeep n r M hA).linear_red (n := k) (b.u t y).cls).symm
  exact congrArg (fun q : YObj n r M A k =>
    Model.red (M := Z n r M (g.K t.val.slots)) (n := k) (q.incl hA.sub).cls) he

end HTRange.S
