import Range.SCopyCore
import Range.SMakePull
import Range.LChart

/-! # Taking a marked face and keeping exactly the chart image -/
noncomputable section
namespace HTRange.S
open FiniteTransport FiniteOrderTools.Placement.Linear

variable {n r p k B : ℕ} {g : Grid p n (r-1) B} {M : Marks}

/-- Check both the base and every marked coordinate before passing to the quotient. -/
theorem placed_pushes {U V : Set (Addr p)}
    (hg : g.Good) (hU : ∀ a ∈ U, Legal B a)
    {f : U → YObj n r M Set.univ k} {u : YObj n r M (g.K U) k}
    {q : V → YObj n r M Set.univ k} {w : YObj n r M (g.K V) k}
    (hp : g.Places U f u) (hw : g.Places V q w)
    (F : ChartOn r Unit (g.K U)) (sp : Split (g.K V) (F.f () '' g.K U))
    (φ : Addr p → Addr p) (hm : Set.MapsTo φ U V)
    (eq : ∀ a : U, f a = q ⟨φ a.val, hm a.property⟩)
    (hc : ∀ a ∈ U, ∀ x : E n, ‖x‖ ≤ 1 → F.f () (g.chart a x) = g.chart (φ a) x) :
    Local.Pushes (F.f ()) u ((w.restrict sp).incl sp.sub) := by
  constructor
  · exact placed_sends hp.base hw.base F sp φ hm
      (fun a => congrArg YObj.base (eq a)) hc (placed_unit hg hU hp.base)
  · intro i l
    exact placed_sends (hp.entry i l) (hw.entry i l) F sp φ hm
      (fun a => congrArg (fun y => y.entry i l) (eq a)) hc
      (placed_unit hg hU (hp.entry i l))

namespace Bundle
variable {z : Seeds n r p M} (b : Bundle g z)

/-- The face and the kept target have the required conjugate permutations. -/
theorem facet_push (hg : g.Good) (s : Cell p B (k+1)) (hB : 0 < B)
    (i : Fin (k+2)) (F : ChartOn r Unit (g.K s.val.slots))
    (sp : Split (g.K (s.facet hB i).val.slots) (F.f () '' g.K s.val.slots))
    (hc : ∀ a ∈ s.val.slots, ∀ x : E n, ‖x‖ ≤ 1 →
      F.f () (g.chart a x) = g.chart ((s.facetArrow hB i).map a) x)
    (x : z.support) :
    Local.Pushes (F.f ()) ((b.u s x).pull i.succAbove)
      (((b.u (s.facet hB i) x).restrict sp).incl sp.sub) := by
  apply placed_pushes hg s.val.legal (b.places_pull hg s x i.succAbove)
    (b.places (s.facet hB i) x) F sp (s.facetArrow hB i).map
    (fun _ ha => (s.facetArrow hB i).map_mem hB ha) _ hc
  intro a
  exact readAt_facet s hB i x.val a.val

/-- The unsigned face copied into the target equals the same target label
restricted to the clopen image of the source carrier. -/
theorem label_copy_of_chart (hr : 1 ≤ r) (hg : g.Good)
    (s : Cell p B (k+1)) (hB : 0 < B) (i : Fin (k+2))
    (F : ChartOn r Unit (g.K s.val.slots))
    (into : Set.MapsTo (F.f ()) (g.K s.val.slots) (g.K (s.facet hB i).val.slots))
    (sp : Split (g.K (s.facet hB i).val.slots) (F.f () '' g.K s.val.slots))
    (hc : ∀ a ∈ s.val.slots, ∀ x : E n, ‖x‖ ≤ 1 →
      F.f () (g.chart a x) = g.chart ((s.facetArrow hB i).map a) x) :
    (zChart hr M F into).linear (faceLin (Z n r M (g.K s.val.slots)) k i (b.label s)) =
      (zKeep n r M sp).linear (b.label (s.facet hB i)) := by
  simp only [label, map_sum, map_zsmul]
  apply Finset.sum_congr rfl
  intro x _
  erw [faceLin_red (D := Z n r M (g.K s.val.slots)) i (b.u s x).cls,
    (zChart hr M F into).linear_red, (zKeep n r M sp).linear_red]
  obtain ⟨y,hp,he⟩ := zChart_spec hr F into ((b.u s x).pull i.succAbove)
  rw [hp.unique (b.facet_push hg s hB i F sp hc x)] at he
  exact congrArg (fun a => z x.val • Model.red
    (M := Z n r M (g.K (s.facet hB i).val.slots)) (n := k) a) he

end Bundle
end HTRange.S
