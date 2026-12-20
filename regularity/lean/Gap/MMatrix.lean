import Gap.MBase
import FiniteCritical.SpectralProjective

/-! # Determinant-one matrices as invertible maps on homogeneous coordinates -/
noncomputable section
namespace Gap
open Critical.Spectral

def toLin (A : Mat ℝ) : ProjectiveParam ℝ :=
  let p := ContinuousLinearMap.fst ℝ ℝ ℝ
  let q := ContinuousLinearMap.snd ℝ ℝ ℝ
  (A.a • p + A.b • q).prod (A.c • p + A.d • q)

theorem toLin_apply (A : Mat ℝ) (x : ℝ × ℝ) :
    toLin A x = (A.a*x.1 + A.b*x.2, A.c*x.1 + A.d*x.2) := rfl

theorem toLin_one : toLin 1 = 1 := by
  apply ContinuousLinearMap.ext
  intro x
  rw [toLin_apply]
  change (_, _) = x
  simp

theorem toLin_mul (A B : Mat ℝ) : toLin (A*B) = toLin A * toLin B := by
  apply ContinuousLinearMap.ext
  intro x
  rw [mul_apply_eq_comp, toLin_apply, toLin_apply, toLin_apply]
  apply Prod.ext <;> simp only [Mat.mul_a, Mat.mul_b, Mat.mul_c, Mat.mul_d] <;> ring

def homMat (A : Mat ℝ) (h : A.det = 1) : MatGroup ℝ where
  val := toLin A
  inv := toLin A.adj
  val_inv := by rw [← toLin_mul, Mat.mul_adj_of_det h, toLin_one]
  inv_val := by rw [← toLin_mul, Mat.adj_mul_of_det h, toLin_one]

theorem homMat_val {A : Mat ℝ} (ha : A.det = 1) :
    (homMat A ha : ProjectiveParam ℝ) = toLin A := rfl

theorem homMat_mul {A B : Mat ℝ} (ha : A.det = 1) (hb : B.det = 1)
    (hc : (A*B).det = 1) : homMat (A*B) hc = homMat A ha * homMat B hb :=
  Units.ext (toLin_mul A B)

theorem homMat_adj {A : Mat ℝ} (ha : A.det = 1) (hb : A.adj.det = 1) :
    homMat A.adj hb = (homMat A ha)⁻¹ := Units.ext rfl

theorem homMat_one : homMat 1 Mat.det_one = 1 := Units.ext toLin_one

theorem homMat_act {A : Mat ℝ} (ha : A.det = 1) :
    MatGroup.act (homMat A ha) = A.mob := by
  funext x
  rw [MatGroup.act, projective, homMat_val, toLin_apply, Mat.mob, Mat.den]
  simp only [mul_one, smul_eq_mul, div_eq_mul_inv, mul_comm]

theorem homMat_denom {A : Mat ℝ} (ha : A.det = 1) :
    MatGroup.denom (homMat A ha) = A.den := by
  funext x
  rw [MatGroup.denom, homMat_val, toLin_apply, Mat.den]
  simp only [mul_one]

end Gap
