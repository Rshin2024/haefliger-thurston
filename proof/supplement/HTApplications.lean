import HTSmooth
import DirectRange
import OrthoBarAnswer
import GermStrings
import CellsConclusion
import ClassPrism

/-!
# Consequences of the direct proof

These include the adjacent-arrow model, the orthogonal bar, an actual
matrix orbit and the relative CW statement. All use the proved
connectivity result and leave no geometric hypotheses to discharge.
-/
noncomputable section
namespace HaefligerThurston.Consequences
open Geometric
open scoped Topology

/-- Only consecutive arrows are stored in each string of this nerve. -/
theorem adjacent (n i : ℕ) (y : Nerve.AdjacentFramed n) (hi : i ≤ 2*n) :
    Subsingleton (HomotopyGroup.Pi i (Nerve.AdjacentFramed n) y) := by
  let e := (Nerve.fiberHomeo n).symm.trans (PlainHaefliger.fiberHomeo n).symm
  have h := PlainHaefliger.any_point n (e y) i hi
  exact (PlainHaefliger.onHomotopy e y i).injective.subsingleton

theorem orthogonal : OrthoBar.MatrixQuestion := OrthoBar.answer

theorem relative {X : Type} [TopologicalSpace X] [T2Space X]
    (n : ℕ) (hn : 0 < n) (D : Set X) [Topology.RelCWComplex (Set.univ : Set X) D]
    (hd : Cells.Bound (Set.univ : Set X) (2*n)) (f g : C(X,Framed n))
    (e : Set.EqOn f g D) : f.HomotopicRel g D :=
  Cells.relative_framed smooth n hn D hd f g e

theorem from_rotations (n : ℕ) (hn : 0 < n) (hi : n ≤ 5)
    (f : C(Cells.SO n,Framed n)) : f.Homotopic (ContinuousMap.const _ (basepoint n)) :=
  Cells.through_five smooth n hn hi f

/-- The matrix acts on the normal frame. Its inverse is the derivative
of the transverse coordinate (A,z) ↦ A⁻¹z in the vertical variable. -/
def rotate (n : ℕ) : C(Cells.SO n,Framed n) := by
  let into : C(Cells.SO n,OrthoBar.OMatrix n) :=
    ⟨fun A => ⟨A.val,(Matrix.mem_specialOrthogonalGroup_iff.mp A.property).1⟩,
      continuous_subtype_val.subtype_mk _⟩
  let asGL : C(Cells.SO n,Geometric.GL (Model n)) :=
    ⟨fun A => ((OrthoBar.matrixHomeo n).symm (into A)).val,
      continuous_subtype_val.comp ((OrthoBar.matrixHomeo n).symm.continuous.comp into.continuous)⟩
  exact (Fast.vertex n).comp ((ContinuousMap.const _ 0).prodMk asGL⁻¹)

theorem orbit (n : ℕ) (hn : 0 < n) (hi : n ≤ 5) :
    (rotate n).Homotopic (ContinuousMap.const _ (basepoint n)) :=
  from_rotations n hn hi _

theorem orbit_five :
    (rotate 5).Homotopic (ContinuousMap.const _ (basepoint 5)) :=
  orbit 5 (by decide) le_rfl

#print axioms adjacent
#print axioms orthogonal
#print axioms relative
#print axioms from_rotations
#print axioms orbit
#print axioms orbit_five
end HaefligerThurston.Consequences
