import FiniteDirect.Order
import FiniteDirect.RankOneCorner
import FiniteDirect.RankOneGuide

/-! Continuous paths to framed vertices and coherence along oriented edges. -/
noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteOrderTools.FiniteGerms.RankOne
open Hur
open scoped Topology unitInterval

variable {n m : ℕ} {o : Framed n} {X : Type} [TopologicalSpace X]

structure Connector (o : Framed n) where
  path : ∀ v : Label n, Path o (showV v)
  cont : Continuous (fun z : Label n × I => path z.1 z.2)

namespace Connector
variable (C : Connector o)

def Respects (s : FramedString n 1) : Prop :=
  ((C.path (label s 0)).trans (side s 0 1)).Homotopic (C.path (label s 1))

def Coherent : Prop := ∀ s, C.Respects s

lemma follows (h : C.Coherent) (s : FramedString n m) {i j : IX m} (e : i < j) :
    ((C.path (label s i)).trans (side s i j)).Homotopic (C.path (label s j)) := by
  have d : side s i j = side (ReadCut.restrict (two i j) s) 0 1 :=
    side_restrict s (two_strict e) 0 1
  rw [d]
  exact h _

def route (s : FramedString n m) (i : IX m) (w : S m) : Path o (s.point w) :=
  (C.path (label s i)).trans (ray s i w)

lemma route_cont (s : X → FramedString n m) (i : IX m) (w : X → S m)
    (h : Continuous (fun x => (s x).str)) (g : ∀ j, Continuous (fun x => (s x).M j))
    (hw : Continuous w) :
    Continuous (fun z : X × I => C.route (s z.1) i (w z.1) z.2) := by
  have v : Continuous (fun x => label (s x) i) :=
    ((continuous_apply i).comp h.subtype_val.fst).prodMk (g i)
  exact Path.trans_continuous_family (fun x => C.path (label (s x) i))
    (C.cont.comp (v.prodMap continuous_id)) (fun x => ray (s x) i (w x))
    (arc_cont s h g (continuous_const (y:=corner i)) hw)

lemma route_before (h : C.Coherent) (s : FramedString n m)
    {i j : IX m} (e : i < j) (w : S m) :
    (C.route s i w).Homotopic (C.route s j w) :=
  ((Path.Homotopic.refl _).hcomp (ray_triangle s i j w).symm).trans
    ((Path.Homotopic.trans_assoc _ _ _).symm.trans ((C.follows h s e).hcomp (.refl _)))

lemma route_class (h : C.Coherent) (s : FramedString n m) (i j : IX m) (w : S m) :
    (C.route s i w).Homotopic (C.route s j w) := by
  rcases lt_trichotomy i j with e | rfl | e
  · exact C.route_before h s e w
  · exact .refl _
  exact (C.route_before h s e w).symm

variable {d : FramedCover n m X} {x : X} {s t : FramedString n m}

def via (e : d.Matches x s) (i : IX m) : Path o (d.realize x) :=
  (C.route s i (d.w x)).cast rfl (d.realize_eq x s e)

lemma via_eq (e : d.Matches x s) (f : d.Matches x t) {i : IX m}
    (hi : (d.w x).val i ≠ 0) : C.via e i = C.via f i := by
  have v : label s i = label t i :=
    Prod.ext ((e.1 i hi).1.trans (f.1 i hi).1.symm) ((e.1 i hi).2.trans (f.1 i hi).2.symm)
  apply Path.ext
  funext u
  simp only [via,route,Path.cast_coe,Path.trans_apply]
  split
  · exact congrArg (fun p => C.path p _) v
  · rename_i h
    suffices a : ∀ r, s.point (lerp (corner i) (d.w x) r) =
        t.point (lerp (corner i) (d.w x) r) from a _
    intro r
    have sub (j) (hj : (lerp (corner i) (d.w x) r).val j ≠ 0) :
        (d.w x).val j ≠ 0 := by
      by_cases g : j = i
      · exact g.symm ▸ hi
      intro hz
      apply hj
      simp [lerp_val,g,hz]
    apply FramedString.point_congr
    · exact fun j hj => ((e.1 j (sub j hj)).1).trans (f.1 j (sub j hj)).1.symm
    · exact fun j l hj hl => (e.2 j l (sub j hj) (sub l hl)).trans
        (f.2 j l (sub j hj) (sub l hl)).symm
    exact fun j hj => (e.1 j (sub j hj)).2.trans (f.1 j (sub j hj)).2.symm

end Connector
end FiniteOrderTools.FiniteGerms.RankOne
