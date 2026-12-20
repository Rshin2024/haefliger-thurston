import FiniteDirect.Order
import FiniteDirect.FrameChoose
import FiniteDirect.LiftFramePoint

/-!
# Realization of finite Cʳ transverse data with frames

Extend the list of vertices to the whole indexing type by repeating
a live vertex. The result is independent of those choices at indices
of weight zero. A fixed choice suffices on a neighborhood of each point.
-/
noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteOrderTools.FiniteGerms
open scoped Topology unitInterval ContDiff
open Hur Filter Set

variable {n m : ℕ} {X : Type} [TopologicalSpace X]

namespace FramedCover
variable (d : FramedCover n m X)

def eval (x : X) : Framed n := (d.matched x).choose.point (d.w x)

lemma eval_eq (x : X) (s : FramedString n m) (h : d.Matches x s) :
    d.eval x = s.point (d.w x) := by
  have a := (d.matched x).choose_spec
  exact FramedString.point_congr _ _ _
    (fun i hi => (a.1 i hi).1.trans (h.1 i hi).1.symm)
    (fun i j hi hj => (a.2 i j hi hj).trans (h.2 i j hi hj).symm)
    (fun i hi => (a.1 i hi).2.trans (h.1 i hi).2.symm)

lemma zone_eval (r : IX m → IX m) : ContinuousOn d.eval (d.Zone r) := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  have c := FramedString.continuous_point (d.onZone r) (fun x => d.w x.val)
    (d.zone_str r) (d.zone_M r) (d.w.continuous.comp continuous_subtype_val)
  exact c.congr (fun x => (d.eval_eq x _ (d.selected_matches r x x.property)).symm)

def realize : C(X,Framed n) := by
  refine ⟨d.eval,continuous_iff_continuousAt.mpr fun x => ?_⟩
  obtain ⟨r,h⟩ := d.choose x
  exact (d.zone_eval r).continuousAt h

lemma realize_eq (x : X) (s : FramedString n m) (h : d.Matches x s) :
    d.realize x = s.point (d.w x) := d.eval_eq x s h

lemma realize_congr (e : FramedCover n m X) (h : d.w = e.w)
    (v : ∀ i x, (d.w x).val i ≠ 0 → d.v i x = e.v i x)
    (g : ∀ i j x, (d.w x).val i ≠ 0 → (d.w x).val j ≠ 0 → d.a i j x = e.a i j x)
    (u : ∀ i x, (d.w x).val i ≠ 0 → d.M i x = e.M i x) : d.realize = e.realize := by
  apply ContinuousMap.ext
  intro x
  obtain ⟨s,hs⟩ := d.matched x
  have he : e.Matches x s := by
    unfold Matches
    rw [← h]
    exact ⟨fun i hi => ⟨(hs.1 i hi).1.trans (v i x hi),(hs.1 i hi).2.trans (u i x hi)⟩,
      fun i j hi hj => (hs.2 i j hi hj).trans (g i j x hi hj)⟩
  rw [d.realize_eq x s hs,e.realize_eq x s he,h]

end FramedCover
end FiniteOrderTools.FiniteGerms
