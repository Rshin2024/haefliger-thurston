import Gap.Base
import Mathlib.Tactic.Ring

/-! # Two by two matrices, adjugates and scalar normalization -/
namespace Gap.Mat

variable {R : Type}

@[simp] lemma one_a [Zero R] [One R] : (1 : Mat R).a = 1 := rfl
@[simp] lemma mul_a [Add R] [Mul R] (X Y : Mat R) : (X*Y).a = X.a*Y.a + X.b*Y.c := rfl
@[simp] lemma adj_a [Neg R] (X : Mat R) : X.adj.a = X.d := rfl
@[simp] lemma scale_a [Mul R] (s : R) (X : Mat R) : (scale s X).a = s*X.a := rfl
@[simp] lemma normalize_a (X : Mat ℤ) (s : ℝ) : (X.normalize s).a = X.a/s := rfl

@[simp] lemma one_b [Zero R] [One R] : (1 : Mat R).b = 0 := rfl
@[simp] lemma mul_b [Add R] [Mul R] (X Y : Mat R) : (X*Y).b = X.a*Y.b + X.b*Y.d := rfl
@[simp] lemma adj_b [Neg R] (X : Mat R) : X.adj.b = -X.b := rfl
@[simp] lemma scale_b [Mul R] (s : R) (X : Mat R) : (scale s X).b = s*X.b := rfl
@[simp] lemma normalize_b (X : Mat ℤ) (s : ℝ) : (X.normalize s).b = X.b/s := rfl

@[simp] lemma one_c [Zero R] [One R] : (1 : Mat R).c = 0 := rfl
@[simp] lemma mul_c [Add R] [Mul R] (X Y : Mat R) : (X*Y).c = X.c*Y.a + X.d*Y.c := rfl
@[simp] lemma adj_c [Neg R] (X : Mat R) : X.adj.c = -X.c := rfl
@[simp] lemma scale_c [Mul R] (s : R) (X : Mat R) : (scale s X).c = s*X.c := rfl
@[simp] lemma normalize_c (X : Mat ℤ) (s : ℝ) : (X.normalize s).c = X.c/s := rfl

@[simp] lemma one_d [Zero R] [One R] : (1 : Mat R).d = 1 := rfl
@[simp] lemma mul_d [Add R] [Mul R] (X Y : Mat R) : (X*Y).d = X.c*Y.b + X.d*Y.d := rfl
@[simp] lemma adj_d [Neg R] (X : Mat R) : X.adj.d = X.a := rfl
@[simp] lemma scale_d [Mul R] (s : R) (X : Mat R) : (scale s X).d = s*X.d := rfl
@[simp] lemma normalize_d (X : Mat ℤ) (s : ℝ) : (X.normalize s).d = X.d/s := rfl

instance [Semiring R] : Monoid (Mat R) where
  mul_assoc X Y Z := by
    ext <;> simp only [mul_a,mul_b,mul_c,mul_d,add_mul,mul_add,mul_assoc] <;> ac_rfl
  one_mul X := by ext <;> simp
  mul_one X := by ext <;> simp

section
variable [CommRing R]

lemma det_mul (X Y : Mat R) : (X*Y).det = X.det * Y.det := by
  simp only [det,mul_a,mul_b,mul_c,mul_d]
  ring

@[simp] lemma det_one : (1 : Mat R).det = 1 := by simp [det]

@[simp] lemma det_adj (X : Mat R) : X.adj.det = X.det := by
  simp [det,mul_comm]

@[simp] lemma adj_one : (1 : Mat R).adj = 1 := by ext <;> simp
@[simp] lemma adj_adj (X : Mat R) : X.adj.adj = X := by ext <;> simp

lemma adj_mul (X : Mat R) : X.adj * X = scale X.det 1 := by
  ext <;> simp [det] <;> ring

lemma mul_adj (X : Mat R) : X * X.adj = scale X.det 1 := by
  ext <;> simp [det] <;> ring

lemma adj_mul_rev (X Y : Mat R) : (X*Y).adj = Y.adj * X.adj := by
  ext <;> simp <;> ring

lemma det_scale (s : R) (X : Mat R) : (scale s X).det = s^2 * X.det := by
  simp only [det,scale_a,scale_b,scale_c,scale_d]
  ring

lemma scale_mul (s : R) (X Y : Mat R) : scale s X * Y = scale s (X*Y) := by
  ext <;> simp <;> ring

lemma mul_scale (s : R) (X Y : Mat R) : X * scale s Y = scale s (X*Y) := by
  ext <;> simp <;> ring

lemma scale_scale (s t : R) (X : Mat R) : scale s (scale t X) = scale (s*t) X := by
  ext <;> simp [mul_assoc]

@[simp] lemma one_scale (X : Mat R) : scale 1 X = X := by ext <;> simp

lemma adj_mul_of_det {X : Mat R} (h : X.det = 1) : X.adj * X = 1 := by
  rw [adj_mul,h,one_scale]

lemma mul_adj_of_det {X : Mat R} (h : X.det = 1) : X * X.adj = 1 := by
  rw [mul_adj,h,one_scale]
end

lemma normalize_mul (X Y : Mat ℤ) (s t : ℝ) :
    (X * Y).normalize (s*t) = X.normalize s * Y.normalize t := by
  ext <;> simp [div_eq_mul_inv] <;> ring

lemma det_normalize (X : Mat ℤ) (s : ℝ) :
    (X.normalize s).det = (X.det : ℝ) / s^2 := by
  simp [det,div_eq_mul_inv]
  ring

lemma adj_normalize (X : Mat ℤ) (s : ℝ) :
    (X.normalize s).adj = X.adj.normalize s := by
  ext <;> simp [neg_div]

@[simp] lemma normalize_one : (1 : Mat ℤ).normalize 1 = 1 := by ext <;> simp

end Gap.Mat
