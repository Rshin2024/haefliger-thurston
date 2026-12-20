import PrefixTaylorResult
/-!
# Exact identification with the ordinary inverse displacement polynomial

The implementation factors one t out of the projected displacement.
This module checks that normalization cancels exactly by homogeneity,
so the polynomial before the shell assignment is independent of t.
-/
noncomputable section
namespace HaefligerThurston.Prefix.Graded.Taylor
open Smooth Polynomial Finset Torus
open scoped Topology ContDiff
variable {ι : Type} [Fintype ι] [DecidableEq ι] {F : Torus.Field ι}

section algebra
variable {A : Type} [CommRing A] [Algebra ℚ A] {D : HaefligerThurston.Chart ι A} {c : A}

lemma nl_scale (hc : Evaluation.Flat D c) (z : A) (U : ι → A) (n : ℕ) (i : ι) :
    Evaluation.nonlinear D z n (c • U) i =
      c^2 * Evaluation.nonlinear D (z*c) n U i := by
  unfold Evaluation.nonlinear
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl;intro j _
  rw [Evaluation.op_scale hc,mul_pow,pow_add]
  simp only [Algebra.smul_def]
  ring

lemma log_scale (hc : Evaluation.Flat D c) (z : A) (V : ι → A) (n m : ℕ) :
    Evaluation.log D z n (c • V) m = c • Evaluation.log D (z*c) n V m := by
  induction m with
  | zero => rw [Evaluation.log,Evaluation.log,smul_zero]
  | succ m ih =>
    funext i
    simp only [Evaluation.log,ih,nl_scale hc,Pi.smul_apply,smul_eq_mul]
    ring
end algebra

lemma flat_C (ι : Type) [Fintype ι] [DecidableEq ι] (c : ℝ) :
    Evaluation.Flat (realChart ι) (C (Evaluation.K ι c)) := by
  intro i
  change Evaluation.Poly.derive _ (C _) = _
  rw [Evaluation.Poly.derive_C,Evaluation.K_flat c i,map_zero]

lemma flat_dilate (ι : Type) [Fintype ι] [DecidableEq ι] (c : ℝ) :
    Evaluation.Flat (realChart ι) (X * C (Evaluation.K ι c)) := by
  intro i
  rw [Derivation.leibniz,flat_C ι c i,Evaluation.Poly.flat (Smooth.chart ι) i,smul_zero,smul_zero,
    zero_add]

def dilate (ι : Type) [Fintype ι] [DecidableEq ι] (c : ℝ) :
    Evaluation.DiffMap (realChart ι) (realChart ι) :=
  Evaluation.Poly.extend (Evaluation.Poly.embed _) (flat_dilate ι c)

lemma dilate_C (c : ℝ) (u : Fun ι) : (dilate ι c).hom (C u) = C u :=
  Evaluation.Poly.extend_C _ _ _

lemma dilate_X (ι : Type) [Fintype ι] [DecidableEq ι] (c : ℝ) :
    (dilate ι c).hom X = X * C (Evaluation.K ι c) :=
  Evaluation.Poly.extend_X _ _

lemma coeff_dilate (c : ℝ) (u : (Fun ι)[X]) (j : ℕ) :
    ((dilate ι c).hom u).coeff j = (Evaluation.K ι c)^j * u.coeff j := by
  induction u using Polynomial.induction_on' with
  | add f g h k =>
    rw [map_add,coeff_add,h,k,coeff_add,mul_add]
  | monomial n a =>
    rw [←C_mul_X_pow_eq_monomial,map_mul,map_pow,dilate_X,dilate_C,mul_pow,
      ←map_pow,mul_comm (X^n),←mul_assoc,←map_mul,coeff_C_mul_X_pow,coeff_C_mul_X_pow]
    split
    next e => rw [e,mul_comm]
    · rw [mul_zero]

def invSeries (n : ℕ) (F : Torus.Field ι) :=
  Evaluation.log (realChart ι) X n (fun i => C (component F i)) (n+1)

lemma component_scale (h : Regular F) (c : ℝ) (i : ι) :
    component (c • F) i = Evaluation.K ι c * component F i := by
  have h' : Regular (c • F) :=
    ⟨(contDiff_const (c:=c)).smul h.smooth,fun v x => congrArg (fun y => c • y) (h.per v x)⟩
  apply Subtype.ext;funext x
  change value x (component (c • F) i) = value x (Evaluation.K ι c * component F i)
  rw [component_apply h',map_mul,Evaluation.value_K,component_apply h,Pi.smul_apply,PiLp.smul_apply]
  rfl

lemma series_scale (h : Regular F) (c : ℝ) (n : ℕ) :
    invSeries n (c • F) = C (Evaluation.K ι c) • ((dilate ι c).hom ∘ invSeries n F) := by
  let U := fun i => C (component F i)
  have e : (fun i => C (component (c • F) i)) = C (Evaluation.K ι c) • U := by
    funext i
    rw [component_scale h,map_mul];rfl
  have he : (dilate ι c).hom ∘ U = U := funext fun i => dilate_C c _
  change Evaluation.log _ _ _ _ _ = _ • ((dilate ι c).hom ∘ Evaluation.log _ _ _ U _)
  rw [e,log_scale (flat_C ι c),(dilate ι c).log_map,dilate_X,he]

lemma homogeneous (h : Regular F) (c : ℝ) (n a : ℕ) :
    logAt n (c • F) a = c^a • logAt n F a := by
  change grades (n+2) (invSeries n (c • F)) a = c^a • grades (n+2) (invSeries n F) a
  rw [series_scale h,grades,grades]
  split
  next ha =>
    funext x;ext i
    change value x ((C (Evaluation.K ι c) * (dilate ι c).hom (invSeries n F i)).coeff (a-1)) =
      (c^a) * value x ((invSeries n F i).coeff (a-1))
    rw [coeff_C_mul,coeff_dilate,←mul_assoc,←pow_succ',Nat.sub_add_cancel (mem_Ico.mp ha).1,
      map_mul,map_pow,Evaluation.value_K]
  · rw [smul_zero]

theorem ordinary (n : ℕ) (h : Regular F) (t : ℝ) :
    total t (n+2) (logAt n F) = total 1 (n+2) (logAt n (t • F)) := by
  apply Finset.sum_congr rfl;intro a _
  rw [homogeneous h,one_pow,one_smul]

theorem projected_formula (n : ℕ) {t H : ℝ} (ht : 0<t) (hH : 0≤H) (g : Torus.Field ι) :
    logarithm n t H g = total 1 (n+2) (logAt n (select (nominal H (n+2)) (g-id))) := by
  have h := select_cube (show 0 ≤ nominal H (n+2) by unfold nominal;positivity) (g-id)
  rw [logarithm,input,ordinary n (scalar_cube h t⁻¹).toRegular,
    smul_inv_smul₀ ht.ne']

end HaefligerThurston.Prefix.Graded.Taylor
