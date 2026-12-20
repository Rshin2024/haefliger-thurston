import Ortho.Nerve
import Ortho.Fiber
import Audit.StringsRealization

/-! The linear inclusion on the usual matrices and consecutive-bar coordinates. -/
noncomputable section
namespace RegularityProfile.Ortho
open HaefligerThurston.Geometric (bar Lists)
open HaefligerThurston.Geometric.OrthoReduction
  (OMatrix coordinates matrixIso matrix_symm_continuous barMap)
open scoped Topology unitInterval

variable {n k : ℕ}

/-- Regard an orthogonal array as an array of invertible linear maps. -/
def asLinear (A : Lists (OMatrix n) k) : LinearNerve n k :=
  (PlainHaefliger.linearLevel n k).symm
    (HaefligerThurston.Geometric.OrthoReduction.forget
      ((barMap (matrixIso n).symm (matrix_symm_continuous n)).app k A))

theorem asLinear_coordinates (A : Lists (OMatrix n) k) (i j : V k) :
    coordinates n ((asLinear A).val i j) = (A.val i j).val :=
  congrArg Subtype.val ((matrixIso n).apply_symm_apply (A.val i j))

theorem inclusion_cell (t : Δ k) (A : Lists (OMatrix n) k) :
    inclusion n ((bar (OMatrix n)).cell t A) =
      Quot.mk (Face (linearFace n)) ⟨k,t,asLinear A⟩ := rfl

def stringPole (n : ℕ) : StringBO n :=
  Quot.mk (Face (edgeFace n)) ⟨0,stdSimplex.vertex 0,1⟩

theorem stringsHomeo_pole (n : ℕ) : stringsHomeo n (stringPole n) = pole n := by
  let p := HaefligerThurston.Geometric.neutral (OMatrix n) 0
  have he : complete (1 : OString n 0) = p :=
    (edgeHomeo n 0).injective (Subsingleton.elim _ _)
  exact congrArg (bar (OMatrix n)).point he

variable [Regularity]

def stringClassifier (n : ℕ) : C(Audit.BGermString n,StringBO n) :=
  ⟨fun y => (stringsHomeo n).symm (classifier n ((Audit.germRealizationHomeo n).symm y)),
    (stringsHomeo n).symm.continuous.comp ((classifier n).continuous.comp
      (Audit.germRealizationHomeo n).symm.continuous)⟩

theorem stringClassifier_square (x : BGamma n) :
    stringsHomeo n (stringClassifier n (Audit.germRealizationHomeo n x)) = classifier n x := by
  change stringsHomeo n ((stringsHomeo n).symm
    (classifier n ((Audit.germRealizationHomeo n).symm (Audit.germRealizationHomeo n x)))) = _
  rw [Homeomorph.symm_apply_apply, Homeomorph.apply_symm_apply]

abbrev StringFiber (n : ℕ) :=
  {z : Audit.BGermString n × C(I,StringBO n) //
    z.2 0 = stringClassifier n z.1 ∧ z.2 1 = stringPole n}

def stringFiberHomeo (n : ℕ) : OrthogonalFiber n ≃ₜ StringFiber n := by
  refine ((Audit.germRealizationHomeo n).prodCongr
    ((Homeomorph.refl I).arrowCongr (stringsHomeo n).symm)).subtype ?_
  intro z
  change z.2 0 = classifier n z.1 ∧ z.2 1 = pole n ↔
    (stringsHomeo n).symm (z.2 0) = stringClassifier n (Audit.germRealizationHomeo n z.1) ∧
    (stringsHomeo n).symm (z.2 1) = stringPole n
  rw [Homeomorph.symm_apply_eq, Homeomorph.symm_apply_eq,
    stringClassifier_square, stringsHomeo_pole]

end RegularityProfile.Ortho
