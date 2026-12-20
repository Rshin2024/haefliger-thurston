import FiniteDirect.RelationsPlot
import FiniteDirect.CylinderSweep

/-!
# Smooth prisms in a marked collar

The spatial vertices of a prism miss a common index. Thus the spatial
projection factors through one fixed facet on the whole simplex. Only
the proof of smoothness uses this choice. The plot itself is defined by
the continuous boundary map and is natural under every vertex map.
-/

noncomputable section
namespace FiniteDirect.Recovery.Relations

open FiniteOrderTools Hur Hur.SphereGlue FiniteTransport
open Cylinder (Miss)
open scoped Topology ContDiff unitInterval

namespace CollarPlot

variable {J ι : Type} {k j m : ℕ}

/-- Delete the omitted index. At the last vertex the injection is castSucc. -/
theorem delete_index (i z : Fin (k+2)) (h : z ≠ i) :
    ∃ w : Fin (k+1), i.succAbove w = z := by
  induction i using Fin.lastCases with
  | last => exact Fin.exists_succAbove_eq h
  | cast p => exact ⟨p.predAbove z,Fin.succAbove_predAbove h⟩

theorem factor (v : Fin (j+1) → Fin (k+2) × Bool) (hv : Miss v) :
    ∃ (i : Fin (k+2)) (w : Fin (j+1) → Fin (k+1)), ∀ t : Δ j,
      (Cylinder.SweepPlot.run v hv t).2 = facePoint i (stdSimplex.map w t) := by
  obtain ⟨i,h⟩ := hv
  choose w hw using fun l => delete_index i (v l).1 (h l)
  refine ⟨i,w,?_⟩
  intro t
  apply Subtype.ext
  change stdSimplex.map (Prod.fst ∘ v) t = stdSimplex.map i.succAbove (stdSimplex.map w t)
  rw [stdSimplex.map_comp_apply,show i.succAbove ∘ w = Prod.fst ∘ v from funext hw]

variable (B : Board J ι k) (c : ι) (a : C(Edge k,J → ℝ))
    (hb : ∀ t x, collar c (a x) t x ∈ B.carrier)

def enter : C(Cylinder.X k,X B) where
  toFun p := ⟨collar c (a p.2) p.1 p.2,hb p.1 p.2⟩
  continuous_toFun := by
    have ht : Continuous (fun p : Cylinder.X k => p.1.val) := continuous_fst.subtype_val
    have hx : Continuous (fun p : Cylinder.X k => p.2.val.val) :=
      continuous_snd.subtype_val.subtype_val
    exact (((continuous_const.sub ht).smul (a.continuous.comp continuous_snd)).prodMk
      ((ht.smul continuous_const).prodMk (ht.smul hx))).subtype_mk _

def run (v : Fin (j+1) → Fin (k+2) × Bool) (hv : Miss v) : C(Δ j,X B) :=
  (enter B c a hb).comp (Cylinder.SweepPlot.run v hv)

theorem natural (v : Fin (j+1) → Fin (k+2) × Bool) (hv : Miss v)
    (w : Fin (m+1) → Fin (j+1)) (hw : Miss (v ∘ w)) (x : Δ m) :
    run B c a hb (v ∘ w) hw x = run B c a hb v hv (stdSimplex.map w x) :=
  congrArg (enter B c a hb) (Cylinder.SweepPlot.natural v hv w hw x)

theorem terminal (i : Fin (k+2)) (h : Miss (fun l => (i.succAbove l,true))) :
    run B c a hb (fun l => (i.succAbove l,true)) h = sideFace B c i := by
  rw [run,Cylinder.SweepPlot.endpoint]
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  change collar c (a (facePoint i x)) (Cylinder.level true) (facePoint i x) =
    edge c (facePoint i x).val.val
  simp [collar,Cylinder.level,edge]

variable (f : Fin (k+2) → Parameters k → J → ℝ)
    (he : ∀ i x, a (facePoint i x) = f i x.val)

include he in
theorem initial (i : Fin (k+2)) (h : Miss (fun l => (i.succAbove l,false))) (x : Δ k) :
    coord (run B c a hb (fun l => (i.succAbove l,false)) h x) =
      start k (f i x.val) := by
  rw [run,Cylinder.SweepPlot.endpoint]
  change collar c (a (facePoint i x)) (Cylinder.level false) (facePoint i x) =
    start k (f i x.val)
  simp [collar,Cylinder.level,he,start]

include he in
theorem smooth [Fintype J] [Fintype ι] [FiniteDirect.Regularity]
    (hs : ∀ i, ContDiff ℝ FiniteDirect.order (f i))
    (v : Fin (j+1) → Fin (k+2) × Bool) (hv : Miss v) :
    Smooth (run B c a hb v hv) := by
  obtain ⟨i,w,h⟩ := factor v hv
  obtain ⟨F,hF,e⟩ := Cylinder.SweepPlot.smooth v hv
  let L : Parameters j →L[ℝ] Parameters k :=
    (FunOnFinite.linearMap ℝ ℝ w).toContinuousLinearMap
  refine ⟨fun y => ((1-(F y).1) • f i (L y),(F y).1 • axis c,(F y).1 • (F y).2),
    ((contDiff_const.sub hF.fst).smul ((hs i).comp L.contDiff)).prodMk
      ((hF.fst.smul contDiff_const).prodMk (hF.fst.smul hF.snd)),?_⟩
  intro t
  dsimp only
  rw [e]
  have ha : a (Cylinder.SweepPlot.run v hv t).2 = f i (L t.val) := by
    rw [h,he]
    rfl
  change _ = collar c (a (Cylinder.SweepPlot.run v hv t).2)
    (Cylinder.SweepPlot.run v hv t).1 (Cylinder.SweepPlot.run v hv t).2
  rw [ha]
  rfl

end CollarPlot

theorem sweep {J ι : Type} [Fintype J] [Fintype ι] [FiniteDirect.Regularity] {k : ℕ}
    (B : Board J ι k) (c : ι) (a : C(Edge k,J → ℝ))
    (f : Fin (k+2) → Parameters k → J → ℝ)
    (hs : ∀ i, ContDiff ℝ FiniteDirect.order (f i))
    (he : ∀ i x, a (facePoint i x) = f i x.val)
    (hb : ∀ t x, collar c (a x) t x ∈ B.carrier) :
    Nonempty (Sweep B c f) :=
  ⟨⟨CollarPlot.run B c a hb,CollarPlot.smooth B c a hb f he hs,
    CollarPlot.natural B c a hb,CollarPlot.initial B c a hb f he,CollarPlot.terminal B c a hb⟩⟩

end FiniteDirect.Recovery.Relations
