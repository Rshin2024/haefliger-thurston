import FiniteDirect.Order
import FiniteDirect.LiftFrameAnchor

/-!
# Continuous cones of homogeneous frames

A frame is prescribed on all live cuts. Its values away from those cuts
are ignored. Reading it at any one live cut gives the same based cone.
-/
noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteOrderTools.FiniteGerms
open scoped Topology unitInterval
open Hur ReadCut Filter

variable {n m : ℕ} {X : Type} [TopologicalSpace X]

structure Frame (z : BGL n) where
  M : ℝ → FiniteGerms.GL (Model n)
  agrees : ∀ {r s : ℝ}, Live (bar (FiniteGerms.GL (Model n))) r z →
    Live (bar (FiniteGerms.GL (Model n))) s z →
    edge (FiniteGerms.GL (Model n)) r s z * M r = M s

namespace Frame
open LiftFrame

variable {z : BGL n} {r : ℝ}

def cone (F : Frame z) : C(I,BGL n) :=
  let r := (exists_live (bar (FiniteGerms.GL (Model n))) z).choose
  anchored (FiniteGerms.GL (Model n)) r z (F.M r)

omit [FiniteDirect.Regularity] in
lemma cone_at (F : Frame z) (h : Live (bar (FiniteGerms.GL (Model n))) r z) :
    F.cone = anchored (FiniteGerms.GL (Model n)) r z (F.M r) := by
  have k := (exists_live (bar (FiniteGerms.GL (Model n))) z).choose_spec
  exact (congrArg (anchored _ _ z) (F.agrees h k).symm).trans (anchored_change h k _)

omit [FiniteDirect.Regularity] in
lemma cone_zero (F : Frame z) : F.cone 0 = z := by
  obtain ⟨r,h⟩ := exists_live (bar (FiniteGerms.GL (Model n))) z
  rw [F.cone_at h]
  exact anchored_start h _

omit [FiniteDirect.Regularity] in
lemma cone_one (F : Frame z) : F.cone 1 = vertex n := by
  obtain ⟨r,h⟩ := exists_live (bar (FiniteGerms.GL (Model n))) z
  rw [F.cone_at h]
  exact anchored_end h _

omit [FiniteDirect.Regularity] in
lemma cone_eq (F H : Frame z)
    (e : ∀ r, Live (bar (FiniteGerms.GL (Model n))) r z → F.M r = H.M r) :
    F.cone = H.cone := by
  obtain ⟨r,h⟩ := exists_live (bar (FiniteGerms.GL (Model n))) z
  rw [F.cone_at h,H.cone_at h,e r h]

omit [FiniteDirect.Regularity] in
lemma continuous_cone {p : X → BGL n} (F : ∀ x, Frame (p x)) (hp : Continuous p)
    (hM : ∀ r, ContinuousOn (fun x => (F x).M r)
      {x | Live (bar (FiniteGerms.GL (Model n))) r (p x)}) :
    Continuous (fun x => (F x).cone) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  obtain ⟨r,h⟩ := exists_live (bar (FiniteGerms.GL (Model n))) (p x)
  have ho : IsOpen {a | Live (bar (FiniteGerms.GL (Model n))) r (p a)} :=
    (isOpen_live _ _).preimage hp
  have he := ho.mem_nhds (x := x) h
  have hc := (anchored_cont h).comp hp.continuousAt
  apply (hc.eval ((hM r).continuousAt he)).congr_of_eventuallyEq
  filter_upwards [he] with y hy
  exact (F y).cone_at hy

def point {b : BGamma n} (F : Frame (normalBundle n b)) : Framed n :=
  ⟨(b,F.cone),F.cone_zero,F.cone_one⟩

lemma point_fst {b : BGamma n} (F : Frame (normalBundle n b)) :
    F.point.val.1 = b := rfl

lemma point_snd {b : BGamma n} (F : Frame (normalBundle n b)) :
    F.point.val.2 = F.cone := rfl

lemma continuous_point {b : X → BGamma n} (F : ∀ x, Frame (normalBundle n (b x)))
    (hb : Continuous b) (hM : ∀ r, ContinuousOn (fun x => (F x).M r)
      {x | Live (bar (FiniteGerms.GL (Model n))) r (normalBundle n (b x))}) :
    Continuous (fun x => (F x).point) := by
  apply Continuous.subtype_mk
  exact hb.prodMk (continuous_cone F ((normalBundle n).continuous.comp hb) hM)

end Frame

lemma FramedString.point_eq_frame (s : FramedString n m) (t : S m)
    (F : Frame (normalBundle n ((gamma (Model n)).cell t s.str)))
    (e : ∀ r i, At t r i → F.M r = s.M i) : s.point t = F.point := by
  let a := normalSimplex (Model n) m s.str
  obtain ⟨r,h⟩ := exists_live (bar (FiniteGerms.GL (Model n))) ((bar _).cell t a)
  have h' : Live (bar (FiniteGerms.GL (Model n))) r
      (normalBundle n ((gamma (Model n)).cell t s.str)) := h
  obtain ⟨i,hi⟩ := h
  apply Subtype.ext
  refine Prod.ext rfl ?_
  change LiftFrame.cone t s.M = F.cone
  rw [F.cone_at h',e r i hi]
  refine Eq.trans ?_ (congrArg (fun c => c (s.M i)) (LiftFrame.anchored_at a hi)).symm
  apply congrArg (LiftFrame.cone t)
  exact funext fun j => (s.frame i j).symm

end FiniteOrderTools.FiniteGerms
