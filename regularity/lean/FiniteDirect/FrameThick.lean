import FiniteDirect.Order
import FiniteDirect.FrameSheetRead
import FiniteDirect.ReadCut

/-!
# Cʳ charts on a uniform spatial cube for every spherical test

The degree of the parameter sphere is unrestricted. A fixed scalar
frame compensates for the single rescaling of the whole spatial cube.
-/
noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteOrderTools.FiniteGerms
open scoped Topology unitInterval ContDiff
open Hur Filter Set

variable {n m : ℕ} {X : Type} [TopologicalSpace X]
namespace Front

set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 800000
set_option maxRecDepth 3000

open Hur.SphereGlue
open FiniteTransport (Parameters)
open FiniteTransport.Box (unitRegion unit_compact unit_origin)
variable {k : ℕ} {d : FramedCover n m (Edge k)} {b : Buffer d} {δ : ℝ}
    {D : Registry b}

namespace Sheet
variable (S : Sheet b δ) (h : Radius D δ)
variable {a j : IX m} {x : Edge k} {z : Model n}


def thick : Above.Thick (S.aim.path h).charts.pullEnd where
  base := S.scale⁻¹
  fn := S.chart D
  smooth _ _ hi _ hz := S.ambient_formula h hi hz
  invertible _ _ hi _ hz := S.invertible h hi hz
  value i x _ := by
    change (D.patch x).read i (S.eval x 0) = (D.patch x).read i ((S.aim.path h).F (1,x))
    rw [S.eval_zero,S.aim.path_Q]
    rfl
  frame i x hi := by
    change fderiv ℝ (S.chart D i x) 0 * (S.scale⁻¹).val =
      ((S.aim.path h).frame i (1,x)).val
    rw [(S.aim.path h).frame_val i (1,x) (interior_subset hi),
      S.aim.path_Q,S.aim.path_T,S.differential h i x (unit_origin _),
      mul_assoc,Units.mul_inv,mul_one,S.eval_zero]
    rfl
  overlap i j x hi hj z hz := by
    have he := ((S.aim.path h).admits (1,x)).valid_here
    exact ⟨(D.patch x).switch i j,he.domain i j,he.arrow i j,
      (S.valid h x hz).domain i j,S.overlap h hi hj hz⟩

end Sheet

theorem thick_family (f : C(Edge k,Framed n)) :
    ∃ m, ∃ d : FramedCover n m (Edge k), Nonempty (Above.Thick d) ∧ f.Homotopic d.realize := by
  let _ : CompactSpace (Edge k) := (sphereHomeo k).symm.compactSpace
  obtain ⟨m,d,h⟩ := extract f
  obtain ⟨b⟩ := Buffer.exists_buffer d
  obtain ⟨D⟩ := Registry.exists_registry b
  obtain ⟨δ,hδ,hD⟩ := D.radius
  obtain ⟨S⟩ := Sheet.exists_sheet b hδ
  have H : Radius D δ := hD
  exact ⟨m,(S.aim.path H).charts.pullEnd,⟨S.thick H⟩,h.trans (S.aim.path H).slides⟩

#print axioms thick_family

end Front
end FiniteOrderTools.FiniteGerms
