import FactorRealEuler

/-!
# The exact numerator of a low-frequency commutator

The first entry is affine wherever the second moves a point or its
image. Thus the Taylor error from evaluating the first entry on the
second displacement vanishes exactly. The other composition is treated
on all of space, including the cutoff region.
-/

noncomputable section
namespace HaefligerThurston.Factor.Concrete
open MeasureTheory Set Metric Coordinates Geometry.Data Word
open scoped ContDiff NNReal commutatorElement

variable {I : Type} [Fintype I] [DecidableEq I]
  {P : Motion I} {A B : Disk (Space I)} {t : ℝ} {f : Space I → Space I}

structure Pair (P : Motion I) (t : ℝ) (f : Space I → Space I) (A B : Disk (Space I)) : Prop where
  pos : 0 < t
  small : t ≤ 1/64
  inside : InnerSupport f
  left : displacement A = t • P.first
  right : displacement B = t⁻¹ • f
  bound : ∀ x, ‖displacement B x‖ ≤ 1/8

namespace Pair

variable (h : Pair P t f A B)
include h
omit [DecidableEq I]

lemma left_value (x : Space I) : A • x = x + t • P.first x := by
  rw [smul_eq,h.left,Pi.smul_apply]

lemma right_value (x : Space I) : B • x = x + t⁻¹ • f x := by
  rw [smul_eq,h.right,Pi.smul_apply]

lemma affine (x : Space I) (hx : ‖x‖ ≤ 3/2) : A • x = P.shift t x := by
  rw [h.left_value,P.first_eq x hx]
  rfl

lemma left_bound (x : Space I) : ‖A • x - x‖ ≤ 3*t := by
  rw [h.left_value,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg h.pos.le,mul_comm 3]
  exact mul_le_mul_of_nonneg_left (P.first_bound x) h.pos.le

lemma right_outer (x : Space I) : f (A • x) = f (P.shift t x) := by
  by_cases hx : ‖x‖ ≤ 3/2
  · rw [h.affine x hx]
  have hd := h.left_bound x
  rw [norm_sub_rev] at hd
  rw [h.inside (A • x) (by linarith [norm_sub_norm_le x (A • x),h.small]),
    h.inside _ (by linarith [P.shift_lower h.pos.le x,h.small])]

lemma left_increment (x : Space I) :
    A • B • x - A • x = (1+t*P.d) • (t⁻¹ • f x) := by
  by_cases hx : 5/4 < ‖x‖
  · have he : B • x = x := by rw [h.right_value,h.inside x hx,smul_zero,add_zero]
    rw [he,h.inside x hx,smul_zero,smul_zero,sub_self]
  have hy : ‖B • x‖ ≤ 3/2 := by
    rw [smul_eq]
    exact (norm_add_le ..).trans (by linarith [h.bound x])
  rw [h.affine _ hy,h.affine x (by linarith),h.right_value,P.shift_formula,P.shift_formula]
  module

lemma numerator (x : Space I) :
    A • B • x - B • A • x = P.finite t f x := by
  rw [h.right_value (A • x),h.right_outer,← sub_sub,h.left_increment,
    Motion.finite,Pi.smul_apply,Pi.sub_apply,Pi.smul_apply,Function.comp_apply,
    smul_sub,smul_comm (1+t*P.d) t⁻¹]

/-- The displacement increment for a tail V of the original product. -/
lemma contribution (V : Disk (Space I)) :
    displacement (⁅A,B⁆ * V) =
      P.finite t f ∘ asHomeo ((B*A)⁻¹ * V) + displacement V := by
  funext x
  let z := ((B*A)⁻¹ * V) • x
  have hz : B • A • z = V • x := by
    unfold z
    rw [← mul_smul,mul_smul ((B*A)⁻¹),smul_inv_smul]
  have he : (⁅A,B⁆ * V) • x = A • B • z := by
    rw [show ⁅A,B⁆ = A * B * (B*A)⁻¹ by rw [commutatorElement_def,mul_inv_rev,mul_assoc]]
    rw [mul_assoc,mul_smul,mul_smul]
  rw [displacement_apply,he,Pi.add_apply,Function.comp_apply,asHomeo_apply,displacement_apply]
  change _ = P.finite t f z + _
  rw [← h.numerator,hz,sub_add_sub_cancel]

lemma comm_support {R : ℝ} (hs : ∀ x, R < ‖x‖ → f x = 0) (x : Space I)
    (hx : R+3*t < ‖x‖) : ⁅A,B⁆ • x = x := by
  have hp := h.pos
  have hb (y : Space I) (hy : R < ‖y‖) : asHomeo B y = y := by
    rw [asHomeo_apply,h.right_value,hs y hy,smul_zero,add_zero]
  have he := Factor.comm_support (asHomeo A) (asHomeo B)
    (by positivity : 0 ≤ 3*t) h.left_bound hb x hx
  exact he

end Pair

omit [DecidableEq I] in
lemma disk_exists (hf : ContDiff ℝ ∞ f) (hk : WithinTwo f)
    (hd : ∀ x, ‖fderiv ℝ f x‖ ≤ 1/2) [Nonempty I] :
    ∃ A : Disk (Space I), displacement A = f := by
  let K : ℝ≥0 := ⟨1/2,by norm_num⟩
  have hK : K < 1 := by rw [← NNReal.coe_lt_coe]; change (1:ℝ)/2 < 1; norm_num
  obtain ⟨A,ha,hf',hi⟩ := perturbation hf hK
    (fun x => (NNReal.coe_le_coe).mp (hd x))
  have hs (x : Space I) (hx : 3 < ‖x‖) : A x = x := by
    rw [ha,hk x (by linarith),add_zero]
  refine ⟨fromHomeo A hf' hi hs,?_⟩
  funext x
  change A x - x = _
  rw [ha,add_sub_cancel_left]

end HaefligerThurston.Factor.Concrete
