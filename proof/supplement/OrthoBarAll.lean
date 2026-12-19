import OrthoBarLiteral
import PlainCompare

/-!
# Question 9.1 with the one-object bar of real orthogonal matrices

The secondary formulation includes codimension zero. The independent
germ question itself keeps its mathlib-only imports.
-/
noncomputable section
namespace HaefligerThurston.Geometric.OrthoBar
open scoped Topology unitInterval

def includeMatrices (n : ℕ) : C(MatrixBO n,BGL n) :=
  ⟨fun y => inclusion n ((barMatrix n).symm y),
    (inclusion n).continuous.comp (barMatrix n).symm.continuous⟩

def reduceMatrices (n : ℕ) : C(BGL n,MatrixBO n) :=
  ⟨fun x => barMatrix n (reduction n x),
    (barMatrix n).continuous.comp (reduction n).continuous⟩

lemma matrices_retract {n : ℕ} (y : MatrixBO n) :
    reduceMatrices n (includeMatrices n y) = y :=
  (congrArg (barMatrix n) (retraction ((barMatrix n).symm y))).trans
    ((barMatrix n).apply_symm_apply y)

lemma matrices_fix {n : ℕ} (y : MatrixBO n) (s : I) :
    motion n (includeMatrices n y) s = includeMatrices n y :=
  motion_fixed _ _

lemma matrices_end {n : ℕ} (x : BGL n) :
    motion n x 1 = includeMatrices n (reduceMatrices n x) :=
  (motion_one x).trans
    (congrArg (inclusion n) ((barMatrix n).symm_apply_apply (reduction n x)).symm)

def matrixRetraction (n : ℕ) : (ContinuousMap.id (BGL n)).HomotopyRel
    ((includeMatrices n).comp (reduceMatrices n)) (Set.range (includeMatrices n)) where
  toFun p := motion n p.2 p.1
  continuous_toFun := ((motion n).continuous.comp continuous_snd).eval continuous_fst
  map_zero_left := motion_zero
  map_one_left := matrices_end
  prop' := by rintro s _ ⟨z,rfl⟩; exact matrices_fix z s

lemma classifier_formula (n : ℕ) :
    matrixClassifier n = (reduceMatrices n).comp (normalBundle n) := rfl

theorem classifier_recovers (n : ℕ) :
    (normalBundle n).Homotopic ((includeMatrices n).comp (matrixClassifier n)) := by
  exact ⟨{
    toFun := fun p => motion n (normalBundle n p.2) p.1
    continuous_toFun := ((motion n).continuous.comp
      ((normalBundle n).continuous.comp continuous_snd)).eval continuous_fst
    map_zero_left := fun _ => motion_zero _
    map_one_left := fun _ => matrices_end _ }⟩

def matrixHomotopy (n i : ℕ) :
    HomotopyGroup.Pi i (OrthogonalFiber n) (orthogonalPoint n) ≃
      HomotopyGroup.Pi i (MatrixFiber n) (matrixPoint n) := by
  rw [←matrixFiber_point]
  exact PlainHaefliger.onHomotopy (matrixFiberHomeo n) (orthogonalPoint n) i

def fullComparison (n i : ℕ) :
    HomotopyGroup.Pi i (PlainHaefliger.Framed n) (PlainHaefliger.basepoint n) ≃
      HomotopyGroup.Pi i (MatrixFiber n) (matrixPoint n) :=
  (PlainHaefliger.homotopyEquiv n i).trans
    ((homotopyEquiv n i).trans (matrixHomotopy n i))

def MatrixQuestion : Prop :=
  ∀ n i : ℕ, i ≤ 2*n →
    Subsingleton (HomotopyGroup.Pi i (MatrixFiber n) (matrixPoint n))

theorem matrix_iff_plain : MatrixQuestion ↔ PlainHaefliger.Question := by
  constructor
  · intro h n i hi
    let _ := h n i hi
    exact (fullComparison n i).injective.subsingleton
  intro h n i hi
  let _ := h n i hi
  exact (fullComparison n i).symm.injective.subsingleton

theorem matrix_iff : MatrixQuestion ↔ SmoothConjecture :=
  matrix_iff_plain.trans PlainHaefliger.question_iff

end HaefligerThurston.Geometric.OrthoBar
