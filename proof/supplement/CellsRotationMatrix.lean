import CellsOrbit
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! A product of two hyperplane reflections, with an explicit first column. -/
noncomputable section
namespace HaefligerThurston.Cells.Rotation
open Matrix

variable {n : ℕ}

lemma unit_iff (v : Column n) : UnitCol v ↔ v ⬝ᵥ v = 1 := by
  simp only [UnitCol, dotProduct, sq]

lemma pole_unit (n : ℕ) : UnitCol (pole n) := by
  rw [unit_iff, pole, dotProduct_single]
  simp

/-- Reflection in the hyperplane perpendicular to a unit column. -/
def reflect (v : Column n) : Matrix (Fin n) (Fin n) ℝ :=
  1 - (2 : ℝ) • vecMulVec v v

lemma orthogonal (v : Column n) (hv : UnitCol v) :
    reflect v ∈ orthogonalGroup (Fin n) ℝ := by
  have hp : vecMulVec v v * vecMulVec v v = vecMulVec v v := by
    rw [vecMulVec_mul_vecMulVec, (unit_iff v).mp hv, one_smul]
  rw [mem_orthogonalGroup_iff, reflect, transpose_sub, transpose_one,
    transpose_smul, transpose_vecMulVec, two_smul]
  simp only [sub_mul, mul_sub, add_mul, mul_add, mul_one, one_mul, hp]
  abel

lemma det_reflect (v : Column n) (hv : UnitCol v) : (reflect v).det = -1 := by
  have h := det_one_add_replicateCol_mul_replicateRow (ι := Unit) ((-2 : ℝ) • v) v
  have he (x : Column n) : replicateCol Unit x * replicateRow Unit v = vecMulVec x v := by
    ext i j
    simp [mul_apply, vecMulVec_apply]
  rw [he, smul_vecMulVec, neg_smul, ← sub_eq_add_neg, dotProduct_smul,
    (unit_iff v).mp hv, smul_eq_mul] at h
  exact h.trans (by ring)

lemma continuous_reflect : Continuous (reflect (n := n)) := by
  apply continuous_matrix
  intro i j
  simp only [reflect, Matrix.sub_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]
  exact continuous_const.sub (continuous_const.mul
    ((continuous_apply i).mul (continuous_apply j)))

/-- The fixed reflection is applied first. Both determinant signs cancel. -/
def turn (v : Column (n+1)) (hv : UnitCol v) : SO (n+1) :=
  ⟨reflect v * reflect (pole n), by
    rw [mem_specialOrthogonalGroup_iff]
    refine ⟨Submonoid.mul_mem _ (orthogonal v hv) (orthogonal _ (pole_unit n)), ?_⟩
    rw [det_mul, det_reflect v hv, det_reflect _ (pole_unit n), neg_mul_neg, one_mul]⟩

lemma continuous_turn {X : Type} [TopologicalSpace X] {v : X → Column (n+1)}
    (h : Continuous v) (hv : ∀ x, UnitCol (v x)) :
    Continuous fun x => turn (v x) (hv x) :=
  ((continuous_reflect.comp h).matrix_mul (continuous_const (y := reflect (pole n)))).subtype_mk _

lemma reflect_pole (v : Column (n+1)) :
    reflect v *ᵥ pole n = pole n - (2 * v 0) • v := by
  rw [pole, mulVec_single_one]
  funext i
  rw [col_apply, reflect, Matrix.sub_apply, Matrix.smul_apply, one_apply, vecMulVec_apply,
    Pi.sub_apply, Pi.single_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  ring

lemma turn_column (v : Column (n+1)) (hv : UnitCol v) :
    column (turn v hv) = (2 * v 0) • v - pole n := by
  have he : reflect (pole n) *ᵥ pole n = -pole n := by
    rw [reflect_pole, show pole n 0 = 1 by simp [pole], mul_one, two_smul]
    abel
  change (reflect v * reflect (pole n)).col 0 = _
  rw [← mulVec_single_one]
  change (reflect v * reflect (pole n)) *ᵥ pole n = _
  rw [← mulVec_mulVec, he, mulVec_neg, reflect_pole, neg_sub]

end HaefligerThurston.Cells.Rotation
