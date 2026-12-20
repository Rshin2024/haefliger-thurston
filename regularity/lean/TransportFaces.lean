import TransportPlots
import PathsAuditHomology

/-! The face maps agree with mathlib's standard simplex maps. -/
noncomputable section
namespace SmoothTransport
open HaefligerThurston
open AffinePlot (Admits Point Plot Param)
open scoped ContDiff Topology Classical
open Filter
variable {n k : ℕ}

open AffinePlot (corner bary facePoints)
open Finsupp

lemma simplex_map {m : ℕ} (v : Fin (k+1) → Fin (m+1)) (x : Δ k) :
    bary (corner ∘ v) x = stdSimplex.map v x := by
  apply Subtype.ext
  funext j
  erw [AffinePlot.bary_at]
  change _ = FunOnFinite.linearMap ℝ ℝ v x.val j
  rw [FunOnFinite.linearMap_apply_apply,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  simp [corner,Pi.single_apply,eq_comm]

lemma transport_face (x : Plot (E n) (k+1)) (i : Fin (k+2)) :
    transport (x.face i) = face i (transport x) := by
  funext a b
  change Rapid.act ((x.pull (facePoints i)).val b * ((x.pull (facePoints i)).val a)⁻¹) = _
  erw [x.pull_ratio]
  have f : facePoints i = corner ∘ i.succAbove := rfl
  erw [f,simplex_map,simplex_map]
  rfl

def present : AffinePlot.Chain (E n) k →ₗ[ℤ] Chain n k :=
  Finsupp.lmapDomain ℤ ℤ transport

lemma present_one (x : Plot (E n) k) :
    present (AffinePlot.atom x) = single (transport x) 1 := Finsupp.mapDomain_single

lemma faithful : Function.Injective (present (n:=n) (k:=k)) := Finsupp.mapDomain_injective injective

lemma natural (z : AffinePlot.Chain (E n) (k+1)) :
    present (AffinePlot.Stairs.differential k z) = boundary k (present z) := by
  apply AffinePlot.on_support (present.comp (AffinePlot.Stairs.differential k))
    ((boundary k).comp present)
  intro x _
  change present (AffinePlot.Stairs.differential k (AffinePlot.atom x)) =
    boundary k (present (AffinePlot.atom x))
  rw [AffinePlot.Stairs.differential_atom,map_sum,present_one,boundary,
    linearCombination_single,one_smul]
  exact Finset.sum_congr rfl fun i _ => by rw [map_zsmul,present_one,transport_face]

end SmoothTransport
