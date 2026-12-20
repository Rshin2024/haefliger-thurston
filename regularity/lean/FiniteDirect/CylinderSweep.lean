import FiniteDirect.CylinderPrismData

/-!
# Affine prisms over the boundary

A vertex list specifies a spatial affine simplex in the boundary and a
second affine map to the time interval. The missed spatial index certifies
boundary membership without choosing an index to define the map.
-/
noncomputable section
namespace FiniteDirect.Recovery.Cylinder

open FiniteOrderTools Hur Hur.SphereGlue FiniteTransport
open scoped Topology ContDiff unitInterval

namespace SweepPlot

variable {k j m : ℕ}

/-- The time value at a vertex with flag true is the first coordinate of
the corresponding vertex in the standard one-simplex. -/
def bit (v : Fin (j+1) → Fin (k+2) × Bool) (i : Fin (j+1)) : Fin 2 :=
  if (v i).2 then 0 else 1

def time (v : Fin (j+1) → Fin (k+2) × Bool) (x : Δ j) : I := by
  let a := stdSimplex.map (bit v) x
  exact ⟨a.val 0, a.property.1 0,
    (Finset.single_le_sum (f := a.val) (fun i _ => a.property.1 i)
      (Finset.mem_univ 0)).trans_eq a.property.2⟩

lemma time_cont (v : Fin (j+1) → Fin (k+2) × Bool) : Continuous (time v) :=
  (continuous_apply 0 |>.comp (stdSimplex.continuous_map (bit v)).subtype_val).subtype_mk _

lemma missing (v : Fin (j+1) → Fin (k+2) × Bool) (hv : Miss v) (x : Δ j) :
    Rim (stdSimplex.map (Prod.fst ∘ v) x) := by
  obtain ⟨i, hi⟩ := hv
  refine ⟨i, ?_⟩
  change FunOnFinite.linearMap ℝ ℝ (Prod.fst ∘ v) x.val i = 0
  simp [FunOnFinite.linearMap_apply_apply, hi]

def run (v : Fin (j+1) → Fin (k+2) × Bool) (hv : Miss v) : C(Δ j, X k) :=
  ⟨fun x => (time v x, ⟨stdSimplex.map (Prod.fst ∘ v) x, missing v hv x⟩),
    (time_cont v).prodMk ((stdSimplex.continuous_map (Prod.fst ∘ v)).subtype_mk _)⟩

lemma smooth [FiniteDirect.Regularity] (v : Fin (j+1) → Fin (k+2) × Bool) (hv : Miss v) :
    Smooth (run v hv) := by
  let t := (ContinuousLinearMap.proj 0 : (Fin 2 → ℝ) →L[ℝ] ℝ).comp
    (FunOnFinite.linearMap ℝ ℝ (bit v)).toContinuousLinearMap
  let b := (FunOnFinite.linearMap ℝ ℝ (Prod.fst ∘ v)).toContinuousLinearMap
  exact ⟨fun y => (t y,b y), t.contDiff.prodMk b.contDiff, fun _ => rfl⟩

lemma natural (v : Fin (j+1) → Fin (k+2) × Bool) (hv : Miss v)
    (w : Fin (m+1) → Fin (j+1)) (hw : Miss (v ∘ w)) (x : Δ m) :
    run (v ∘ w) hw x = run v hv (stdSimplex.map w x) := by
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · change (stdSimplex.map (bit (v ∘ w)) x).val 0 =
      (stdSimplex.map (bit v) (stdSimplex.map w x)).val 0
    rw [stdSimplex.map_comp_apply]
    rfl
  · change stdSimplex.map (Prod.fst ∘ (v ∘ w)) x =
      stdSimplex.map (Prod.fst ∘ v) (stdSimplex.map w x)
    rw [stdSimplex.map_comp_apply]
    rfl

lemma endpoint (c : Bool) (i : Fin (k+2)) (hi : Miss (fun a => (i.succAbove a,c))) :
    run (fun a => (i.succAbove a,c)) hi = sideFace c i := by
  apply ContinuousMap.ext
  intro x
  refine Prod.ext (Subtype.ext ?_) rfl
  change FunOnFinite.linearMap ℝ ℝ (bit (fun a => (i.succAbove a,c))) x.val 0 =
    (level c).val
  cases c <;> simp [FunOnFinite.linearMap_apply_apply, bit, level, x.property.2]

end SweepPlot

theorem sweep [FiniteDirect.Regularity] (k : ℕ) : Nonempty (Sweep k) :=
  ⟨⟨SweepPlot.run, SweepPlot.smooth, SweepPlot.natural, SweepPlot.endpoint⟩⟩

end FiniteDirect.Recovery.Cylinder

