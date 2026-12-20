import Uniform.Question
import Audit.Linear
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Instances.Matrix

/-! # Matrix coordinates on the actual linear target

Use the coordinate basis of Euclidean space. The unit group in the question's
endomorphism algebra carries the ordinary subspace topology of invertible
real matrices, including the zero-dimensional case. -/
noncomputable section
namespace RegularityProfile.Audit

open Topology

/-- Ordinary square real matrices, with the product topology on entries. -/
abbrev Entries (n : ℕ) := _root_.Matrix (Fin n) (Fin n) ℝ

def coordinates (n : ℕ) : Matrix n ≃ₐ[ℝ] Entries n :=
  (Module.End.toContinuousLinearMap (𝕜 := ℝ) (E n)).symm.trans
    (LinearMap.toMatrixAlgEquiv (EuclideanSpace.basisFun (Fin n) ℝ).toBasis)

theorem coordinates_apply {n : ℕ} (A : Matrix n) (i j : Fin n) :
    coordinates n A i j = A (EuclideanSpace.single j 1) i := by
  change LinearMap.toMatrixAlgEquiv (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    A.toLinearMap i j = _
  rw [LinearMap.toMatrixAlgEquiv_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply]
  rfl

theorem coordinates_det {n : ℕ} (A : Matrix n) : (coordinates n A).det = A.det :=
  LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis A.toLinearMap

def coordinatesHomeo (n : ℕ) : Matrix n ≃ₜ Entries n :=
  (coordinates n).toLinearEquiv.toContinuousLinearEquiv.toHomeomorph

theorem matrixUnits_openEmbedding (n : ℕ) :
    IsOpenEmbedding (Units.val : (Matrix n)ˣ → Matrix n) :=
  Units.isOpenEmbedding_val

theorem coordinates_unit_iff {n : ℕ} (A : Matrix n) :
    IsUnit A ↔ (coordinates n A).det ≠ 0 := by
  rw [← isUnit_iff_ne_zero, ← _root_.Matrix.isUnit_iff_isUnit_det, MulEquiv.isUnit_map]

theorem nonzero_det_iff {n : ℕ} (A : Matrix n) : IsUnit A ↔ A.det ≠ 0 := by
  rw [← coordinates_det]
  exact coordinates_unit_iff A

theorem matrixUnits_range (n : ℕ) :
    Set.range (Units.val : (Matrix n)ˣ → Matrix n) = {A : Matrix n | A.det ≠ 0} := by
  ext A
  exact nonzero_det_iff A

theorem matrixEntries_openEmbedding (n : ℕ) :
    IsOpenEmbedding (fun u : (Matrix n)ˣ => coordinates n u.val) :=
  (coordinatesHomeo n).isOpenEmbedding.comp (matrixUnits_openEmbedding n)

theorem matrixEntries_range (n : ℕ) :
    Set.range (fun u : (Matrix n)ˣ => coordinates n u.val) =
      {B : Entries n | B.det ≠ 0} := by
  ext B
  obtain ⟨A, rfl⟩ := (coordinates n).surjective B
  change (∃ u : (Matrix n)ˣ, coordinates n u.val = coordinates n A) ↔
    (coordinates n A).det ≠ 0
  simp only [(coordinates n).injective.eq_iff]
  exact coordinates_unit_iff A

/-- Forget the inverse and record the usual Euclidean entries of an invertible map. -/
def matrixHomeo (n : ℕ) : (Matrix n)ˣ ≃ₜ {A : Entries n // A.det ≠ 0} :=
  (matrixEntries_openEmbedding n).toIsEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (matrixEntries_range n))

theorem matrixHomeo_apply {n : ℕ} (A : (Matrix n)ˣ) (i j : Fin n) :
    (matrixHomeo n A).val i j = A.val (EuclideanSpace.single j 1) i :=
  coordinates_apply _ _ _

theorem matrixHomeo_mul {n : ℕ} (A B : (Matrix n)ˣ) :
    (matrixHomeo n (A * B)).val = (matrixHomeo n A).val * (matrixHomeo n B).val :=
  map_mul (coordinates n) A.val B.val

theorem matrixHomeo_one (n : ℕ) : (matrixHomeo n 1).val = 1 :=
  map_one (coordinates n)

theorem matrixHomeo_inv {n : ℕ} (A : (Matrix n)ˣ) :
    (matrixHomeo n A⁻¹).val = (matrixHomeo n A).val⁻¹ := by
  symm
  apply _root_.Matrix.inv_eq_right_inv
  rw [← matrixHomeo_mul, mul_inv_cancel, matrixHomeo_one]

theorem entries_nonsingular_open (n : ℕ) : IsOpen {A : Entries n | A.det ≠ 0} :=
  matrixEntries_range n ▸ (matrixEntries_openEmbedding n).isOpen_range

/-- Consecutive invertible matrices in the topology on their entries. -/
def linearEntriesHomeo (n k : ℕ) :
    LinearNerve n k ≃ₜ (Fin k → {A : Entries n // A.det ≠ 0}) :=
  (linearHomeo n k).trans (Homeomorph.piCongrRight (fun _ => matrixHomeo n))

theorem linearEntriesHomeo_apply {n k : ℕ} (A : LinearNerve n k) (e : Fin k) (i j : Fin n) :
    (linearEntriesHomeo n k A e).val i j =
      A.val e.castSucc e.succ (EuclideanSpace.single j 1) i :=
  matrixHomeo_apply (linearHomeo n k A e) i j

/-- Each consecutive matrix of a differentiated germ string consists of
the derivatives in the standard coordinate directions. -/
theorem differentiate_entries [Regularity] {n k : ℕ} (p : GermNerve n k) (e : Fin k)
    (i j : Fin n) :
    (linearEntriesHomeo n k (differentiate p) e).val i j =
      derivative (p.val.2 e.castSucc e.succ) (EuclideanSpace.single j 1) i :=
  linearEntriesHomeo_apply (differentiate p) e i j

end RegularityProfile.Audit
