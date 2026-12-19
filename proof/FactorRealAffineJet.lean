import FactorRealResidual
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Ordered derivatives of the affine Euler fields

For a direction P(x)=d·x+v, differentiation of the directional
derivative gives the directional derivative of the tensor plus
r·d times that tensor. The affine substitution has the exact
factor (1+t·d)^r.
-/

noncomputable section
namespace HaefligerThurston.Factor.Concrete
open MeasureTheory Set Metric Coordinates Geometry.Data
open scoped ContDiff

structure Motion (I : Type) [Fintype I] where
  d : ℝ
  v : Space I
  lower : 0 ≤ d
  upper : d ≤ 1
  unit : ‖v‖ ≤ 1

namespace Motion
variable {I : Type} [Fintype I] [DecidableEq I] (P : Motion I)
  {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

def vector (x : Space I) := P.d • x + P.v
def shift (t : ℝ) (x : Space I) := x + t • P.vector x
def direction (f : Space I → V) (x : Space I) := fderiv ℝ f x (P.vector x)
def bracket (f : Space I → Space I) := P.d • f - P.direction f
def finite (t : ℝ) (f : Space I → Space I) :=
  t⁻¹ • ((1+t*P.d) • f - f ∘ P.shift t)

omit [DecidableEq I] in
lemma vector_smooth : ContDiff ℝ ∞ P.vector :=
  (contDiff_id.const_smul P.d).add contDiff_const

omit [DecidableEq I] in
lemma vector_d (x : Space I) :
    fderiv ℝ P.vector x = P.d • ContinuousLinearMap.id ℝ (Space I) := by
  change fderiv ℝ (fun y => (P.d • (id : Space I → Space I)) y + P.v) x = _
  rw [fderiv_add_const,fderiv_const_smul differentiableAt_id,fderiv_id]

omit [DecidableEq I] in
lemma vector_bound (x : Space I) : ‖P.vector x‖ ≤ ‖x‖+1 := by
  apply (norm_add_le ..).trans
  rw [norm_smul,Real.norm_of_nonneg P.lower]
  exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) P.upper) P.unit

omit [DecidableEq I] in
lemma shift_formula (t : ℝ) (x : Space I) :
    P.shift t x = t • P.v + (1+t*P.d) • x := by
  unfold shift vector
  module

omit [DecidableEq I] in
lemma shift_smooth (t : ℝ) : ContDiff ℝ ∞ (P.shift t) :=
  contDiff_id.add (P.vector_smooth.const_smul t)

omit [DecidableEq I] in
lemma direction_smooth {f : Space I → V} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (P.direction f) :=
  (hf.fderiv_right (m:=∞) (by simp)).clm_apply P.vector_smooth

omit [DecidableEq I] in
lemma direction_derivative {f : Space I → V} (hf : ContDiff ℝ ∞ f) (x : Space I) :
    fderiv ℝ (P.direction f) x =
      P.d • fderiv ℝ f x + P.direction (fderiv ℝ f) x := by
  have hd := hf.fderiv_right (m:=∞) (by simp)
  have hs := (hf.contDiffAt (x:=x)).isSymmSndFDerivAt (by simp)
  unfold direction
  rw [fderiv_clm_apply (hd.differentiable (by simp) x)
    (P.vector_smooth.differentiable (by simp) x),P.vector_d]
  apply ContinuousLinearMap.ext
  intro w
  rw [add_apply,add_apply,ContinuousLinearMap.comp_apply,smul_apply,smul_apply,
    ContinuousLinearMap.id_apply,map_smul,ContinuousLinearMap.flip_apply,hs.eq]

omit [DecidableEq I] in
lemma direction_linear {f : Space I → V} (hf : ContDiff ℝ ∞ f) (L : V →L[ℝ] W)
    (x : Space I) : P.direction (L ∘ f) x = L (P.direction f x) := by
  rw [direction,(L.hasFDerivAt.comp x (hf.differentiable (by simp) x).hasFDerivAt).fderiv]
  rfl

theorem direction_components {f : Space I → Space I} (hf : ContDiff ℝ ∞ f)
    (r : ℕ) : components I (P.direction f) r =
      P.direction (components I f r) + ((r:ℝ)*P.d) • components I f r := by
  induction r with
  | zero =>
    funext x
    rw [components,components,Pi.add_apply,Pi.smul_apply,Nat.cast_zero,zero_mul,zero_smul,
      add_zero,P.direction_linear hf,Function.comp_apply]
  | succ r ih =>
    have h := components_smooth hf r
    have hd := h.fderiv_right (m:=∞) (by simp)
    have ha : ContDiff ℝ ∞ (((r:ℝ)*P.d) • components I f r) := h.const_smul ((r:ℝ)*P.d)
    funext x
    rw [components,components,ih,Pi.add_apply,Pi.smul_apply,P.direction_linear hd,
      Function.comp_apply,Function.comp_apply,
      fderiv_add ((P.direction_smooth h).differentiable (by simp) x)
        (ha.differentiable (by simp) x),
      P.direction_derivative h,fderiv_const_smul (h.differentiable (by simp) x),
      map_add,map_add,map_smul,map_smul,Nat.cast_succ]
    module

theorem shifted_components {f : Space I → Space I} (hf : ContDiff ℝ ∞ f)
    (t : ℝ) (r : ℕ) (x : Space I) :
    components I (f ∘ P.shift t) r x =
      (1+t*P.d)^r • components I f r (P.shift t x) := by
  let g := fun y => f (t • P.v + y)
  have hg : ContDiff ℝ ∞ g := hf.comp (contDiff_const.add contDiff_id)
  have he : f ∘ P.shift t = fun z => g ((1+t*P.d) • z) := by
    funext z; rw [Function.comp_apply,P.shift_formula]
  rw [components_eq (hf.comp (P.shift_smooth t)),components_eq hf,Function.comp_apply,
    Function.comp_apply,he,iteratedFDeriv_comp_const_smul _ (i:=r) (hg.of_le (by simp)),
    map_smul,P.shift_formula]
  unfold g
  rw [iteratedFDeriv_comp_add_left]

variable {f : Space I → Space I}
omit [DecidableEq I] in
lemma bracket_smooth (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (P.bracket f) :=
  (hf.const_smul P.d).sub (P.direction_smooth hf)

omit [DecidableEq I] in
lemma finite_smooth (hf : ContDiff ℝ ∞ f) (t : ℝ) : ContDiff ℝ ∞ (P.finite t f) :=
  ((hf.const_smul (1+t*P.d)).sub (hf.comp (P.shift_smooth t))).const_smul t⁻¹

lemma bracket_components (hf : ContDiff ℝ ∞ f) (r : ℕ) (x : Space I) :
    components I (P.bracket f) r x =
      P.d • components I f r x -
        (P.direction (components I f r) x + ((r:ℝ)*P.d) • components I f r x) := by
  have h : ContDiff ℝ ∞ (P.d • f) := hf.const_smul P.d
  rw [bracket,components_sub h (P.direction_smooth hf),Pi.sub_apply,
    components_scale hf,P.direction_components hf,Pi.add_apply,Pi.smul_apply]

lemma finite_components (hf : ContDiff ℝ ∞ f) (t : ℝ) (r : ℕ) (x : Space I) :
    components I (P.finite t f) r x =
      t⁻¹ • ((1+t*P.d) • components I f r x -
        (1+t*P.d)^r • components I f r (P.shift t x)) := by
  have h : ContDiff ℝ ∞ ((1+t*P.d) • f) := hf.const_smul (1+t*P.d)
  have hu : ContDiff ℝ ∞ ((1+t*P.d) • f - f ∘ P.shift t) := h.sub (hf.comp (P.shift_smooth t))
  rw [finite,components_scale hu,components_sub h (hf.comp (P.shift_smooth t)),Pi.sub_apply,
    components_scale hf,P.shifted_components hf]

end Motion
end HaefligerThurston.Factor.Concrete
