import Range.SBundle
import Range.TSlots
import Range.TFacet
import Range.BRestrict
import Range.LData

/-! # Pointwise action on placed labels, including the grid accumulation set -/
noncomputable section
namespace HTRange.S
open FiniteTransport

variable {n r p k B : ℕ} {g : Grid p n (r-1) B}
    {U V : Set (Addr p)} {M : Marks}

/-- Check the chart equation on occupied slots and then on their closure.
The restriction outside the image gives literal equality with the identity. -/
theorem placed_sends
    {f : U → XObj n r Set.univ k} {u : XObj n r (g.K U) k}
    {q : V → XObj n r Set.univ k} {w : XObj n r (g.K V) k}
    (hp : g.PlacesX U f u) (hw : g.PlacesX V q w)
    (F : ChartOn r Unit (g.K U)) (sp : Split (g.K V) (F.f () '' g.K U))
    (φ : Addr p → Addr p) (hm : Set.MapsTo φ U V)
    (eq : ∀ a : U, f a = q ⟨φ a.val, hm a.property⟩)
    (hc : ∀ a ∈ U, ∀ x : E n, ‖x‖ ≤ 1 → F.f () (g.chart a x) = g.chart (φ a) x)
    (hunit : ∀ (a : U) (s : Δ k) (x : E n), ‖x‖ ≤ 1 → ‖(f a).val.val s x‖ ≤ 1) :
    Local.Sends (F.f ()) u ((w.restrict sp).incl sp.sub) := by
  constructor
  · intro t y hy
    change (w.restrict sp).val.val t (F.f () y) = _
    rw [w.restrict_in sp t (Set.mem_image_of_mem _ hy)]
    have eF := (F.jets.regular ()).continuous
    have he : Set.EqOn (w.val.val t ∘ F.f ()) (F.f () ∘ u.val.val t) (g.K U) := by
      apply g.K_eqOn ((w.val.regular.jets.regular t).continuous.comp eF)
        (eF.comp (u.val.regular.jets.regular t).continuous)
      intro a ha x hx
      let i : U := ⟨a,ha⟩
      let l : V := ⟨φ a,hm ha⟩
      have hfx := hunit i t x hx
      simp only [Function.comp_apply]
      rw [hc a ha x hx]
      change w.val.val t (g.chart l.val x) = F.f () (u.val.val t (g.chart i.val x))
      rw [hw.chart l t x hx, hp.chart i t x hx, hc i.val i.property _ hfx, eq i]
    exact he hy
  · intro t y hy
    exact w.restrict_out sp t hy

/-- The actual ordered coordinate list of a facet is the target list
translated by its anchor. No cast of a plot dimension is necessary. -/
theorem readAt_facet (s : Cell p B (k+1)) (hB : 0 < B) (i : Fin (k+2))
    (x : YObj n r M Set.univ p) (a : Addr p) :
    readAt B (s.V ∘ i.succAbove) x a =
      readAt B (s.facet hB i).V x ((s.facetArrow hB i).map a) := by
  have he : (fun v => point B (join B a ((s.V ∘ i.succAbove) v))) =
      (fun v => point B (join B ((s.facetArrow hB i).map a) ((s.facet hB i).V v))) := by
    funext v
    rw [Function.comp_apply, s.facetArrow_eqn hB i v, Arrow.map, join_assoc]
  unfold readAt
  rw [he]

end HTRange.S
