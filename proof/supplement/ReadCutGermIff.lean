import ReadCutGermCone

/-!
# Converse test for the coordinate criterion

A cone already determines local formulas of precisely the prescribed
kind. Even the fixed-representative condition follows from continuity
because the arrow topology is étalé.
-/
noncomputable section
namespace HaefligerThurston.Geometric.Fast
open scoped Topology ContDiff
open Filter

variable {n m : ℕ} {X : Type} [TopologicalSpace X]
variable {d : FramedCover n m X} {r : C(X,Model n)} {M : C(X,Geometric.GL (Model n))}

namespace Cone
variable (C : Cone d r M)

private lemma chart_at {b : Arrow (Model n)} {z : Model n} (e : src b = z) :
    ∃ g : Chart (Model n), ∃ h : z ∈ g.map.source, b = germ g z h := by
  obtain ⟨g,x,h,rfl⟩ := represent b
  change x = z at e
  subst z
  exact ⟨g,h,rfl⟩

private def chosen (i : IX m) (x : X) : Chart (Model n) :=
  (chart_at (b := C.h i x) rfl).choose

private lemma chosen_eq {i : IX m} {x : X} (h : x ∈ d.U i) :
    ∃ hx : r x ∈ (C.chosen i x).map.source, C.h i x = germ (C.chosen i x) (r x) hx := by
  obtain ⟨p,hp⟩ := (chart_at (b := C.h i x) rfl).choose_spec
  have e := C.source i x h
  have q : r x ∈ (C.chosen i x).map.source := e ▸ p
  exact ⟨q,hp.trans (germ_eq.mpr ⟨e,EventuallyEq.rfl⟩)⟩

private lemma chosen_fixed (i : IX m) (x : X) (h : x ∈ d.U i) :
    ∀ᶠ y in 𝓝 x, (C.chosen i x).map =ᶠ[𝓝 (r y)] (C.chosen i y).map := by
  obtain ⟨p,hp⟩ := C.chosen_eq h
  have he : C.h i x ∈ Set.range (sheet (C.chosen i x)) := ⟨⟨r x,p⟩,hp.symm⟩
  have hu := (d.isOpen i).mem_nhds h
  have hc := (C.cont i).continuousAt hu
  filter_upwards [hu,hc.preimage_mem_nhds ((sheet_range_open _).mem_nhds he)] with y hy hq
  obtain ⟨u,hu⟩ := hq
  obtain ⟨v,hv⟩ := C.chosen_eq hy
  obtain ⟨e,w⟩ := germ_eq.mp (hu.trans hv)
  rw [← e]
  exact w

private lemma chosen_value (i : IX m) (x : X) (h : x ∈ d.U i) :
    (C.chosen i x).map (r x) = d.v i x := by
  obtain ⟨p,hp⟩ := C.chosen_eq h
  exact (congrArg tgt hp).symm.trans (C.target i x h)

lemma coordinates : Coordinates d r M (fun i x => (C.chosen i x).map) := by
  refine ⟨?_,C.chosen_fixed,C.chosen_value,?_,?_⟩
  · intro i x h
    obtain ⟨p,_⟩ := C.chosen_eq h
    let g := C.chosen i x
    filter_upwards [g.map.open_source.mem_nhds p] with z hz
    exact g.smooth.contDiffAt (g.map.open_source.mem_nhds hz)
  · intro i x h
    obtain ⟨p,hp⟩ := C.chosen_eq h
    have e := C.frame i x h
    rw [hp] at e
    exact congrArg Units.val e
  · intro i j x hi hj
    obtain ⟨g,hg,eg⟩ := chart_at (d.source i j x hi hj)
    obtain ⟨p,hp⟩ := C.chosen_eq hi
    obtain ⟨q,hq⟩ := C.chosen_eq hj
    have ev := C.chosen_value i x hi
    have hs : (C.chosen i x).map (r x) ∈ g.map.source := ev.symm ▸ hg
    have prod : RepresentsProduct (C.h i x) (d.a i j x)
        (germ ((C.chosen i x).thenMap g) (r x) ⟨p,hs⟩) :=
      ⟨_,_,_,p,hs,hp,eg.trans (germ_eq.mpr ⟨ev.symm,EventuallyEq.rfl⟩),rfl⟩
    have e := (unique_product prod (C.product i j x hi hj)).trans hq
    exact ⟨g,hg,eg,(germ_eq.mp e).2⟩

end Cone

theorem cone_iff_coordinates :
    Nonempty (Cone d r M) ↔ ∃ t, Coordinates d r M t :=
  ⟨fun ⟨C⟩ => ⟨_,C.coordinates⟩,fun ⟨_,h⟩ => h.nonempty⟩

end HaefligerThurston.Geometric.Fast
