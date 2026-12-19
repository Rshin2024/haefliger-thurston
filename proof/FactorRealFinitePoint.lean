import FactorRealTaylor

/-!
# Exact finite affine numerator and pointwise Taylor errors
-/

noncomputable section
namespace HaefligerThurston.Factor.Concrete
open MeasureTheory Set Metric Coordinates Geometry.Data
open scoped ContDiff

def linCost : ℕ → ℝ
  | 0 => 0
  | r+1 => 2*linCost r + 1

def quadCost : ℕ → ℝ
  | 0 => 0
  | r+1 => quadCost r + linCost r

lemma linCost_nn (r : ℕ) : 0 ≤ linCost r := by
  induction r with
  | zero => exact le_rfl
  | succ r ih => rw [linCost]; positivity

lemma quadCost_nn (r : ℕ) : 0 ≤ quadCost r := by
  induction r with
  | zero => exact le_rfl
  | succ r ih => exact add_nonneg ih (linCost_nn r)

lemma power_errors {x t : ℝ} (hx : 0 ≤ x) (hxt : x ≤ t) (ht : t ≤ 1) (r : ℕ) :
    |(1+x)^r - 1| ≤ linCost r * t ∧
    |(1+x)^r - 1 - (r:ℝ)*x| ≤ quadCost r * t^2 := by
  have ht' := hx.trans hxt
  induction r with
  | zero => norm_num [linCost,quadCost]
  | succ r ih =>
    rw [pow_succ,Nat.cast_succ,linCost,quadCost]
    constructor
    · rw [show (1+x)^r*(1+x)-1 = ((1+x)^r-1)*(1+x)+x by ring]
      apply (abs_add_le ..).trans
      rw [abs_mul,abs_of_nonneg hx,abs_of_nonneg (by positivity : 0 ≤ 1+x)]
      have hl := mul_le_mul ih.1 (show 1+x ≤ 2 by linarith) (by positivity)
        ((abs_nonneg _).trans ih.1)
      linarith only [hl,hxt]
    · rw [show (1+x)^r*(1+x)-1-((r:ℝ)+1)*x =
          ((1+x)^r-1-(r:ℝ)*x)+((1+x)^r-1)*x by ring]
      apply (abs_add_le ..).trans
      rw [abs_mul,abs_of_nonneg hx]
      have hl := mul_le_mul ih.1 hxt hx ((abs_nonneg _).trans ih.1)
      linarith only [hl,ih.2]

variable {I : Type} [Fintype I] [DecidableEq I] {f : Space I → Space I} {t : ℝ}

def InnerSupport (f : Space I → Space I) : Prop := ∀ x, 5/4 < ‖x‖ → f x = 0

omit [DecidableEq I] in
lemma InnerSupport.two (h : InnerSupport f) : WithinTwo f := fun x hx => h x (by linarith)

lemma InnerSupport.jets (h : InnerSupport f) (k : ℕ) (x : Space I) (hx : 5/4 < ‖x‖) :
    components I f k x = 0 := by
  apply components_support (isClosed_closedBall (x:=(0:Space I)) (ε:=5/4))
  · intro y hy; exact h y (by simpa [mem_closedBall_zero_iff] using hy)
  · simpa [mem_closedBall_zero_iff] using hx

namespace Motion
variable (P : Motion I)

def travel (t : ℝ) : Space I → Space I := t • P.vector

omit [DecidableEq I] in
lemma travel_smooth (t : ℝ) : ContDiff ℝ ∞ (P.travel t) := P.vector_smooth.const_smul t

omit [DecidableEq I] in
lemma travel_small (ht : 0 ≤ t) (hu : t ≤ 1/8) (x : Space I) :
    ‖fderiv ℝ (P.travel t) x‖ ≤ 1/2 := by
  rw [travel,fderiv_const_smul (P.vector_smooth.differentiable (by simp) x),P.vector_d,
    norm_smul,norm_smul,Real.norm_of_nonneg P.lower,Real.norm_of_nonneg ht]
  have h := mul_le_of_le_one_right P.lower
    (ContinuousLinearMap.norm_id_le (𝕜:=ℝ) (E:=Space I))
  exact (mul_le_of_le_one_right ht (h.trans P.upper)).trans (by linarith)

omit [DecidableEq I] in
lemma travel_bound (ht : 0 ≤ t) (x : Space I) (hx : x ∈ closedBall (0:Space I) 2) :
    ‖P.travel t x‖ ≤ 3*t := by
  rw [travel,Pi.smul_apply,norm_smul,Real.norm_of_nonneg ht,mul_comm 3]
  exact mul_le_mul_of_nonneg_left ((P.vector_bound x).trans
    (by linarith [mem_closedBall_zero_iff.mp hx])) ht

omit [DecidableEq I] in
lemma shift_lower (ht : 0 ≤ t) (x : Space I) : ‖x‖ ≤ ‖P.shift t x‖ + t := by
  have hd := P.lower
  have h := norm_sub_le (t • P.v + (1+t*P.d) • x) (t • P.v)
  rw [add_sub_cancel_left,norm_smul (1+t*P.d),norm_smul t P.v,
    Real.norm_of_nonneg ht,Real.norm_of_nonneg (by positivity : 0 ≤ 1+t*P.d)] at h
  rw [P.shift_formula]
  linarith only [h,mul_le_of_le_one_right ht P.unit,
    le_mul_of_one_le_left (norm_nonneg x) (le_add_of_nonneg_right (mul_nonneg ht hd))]

omit [DecidableEq I] in
lemma finite_support (h : InnerSupport f) (ht : 0 ≤ t) (hu : t ≤ 1/8) :
    WithinTwo (P.finite t f) := by
  intro x hx
  rw [finite,Pi.smul_apply,Pi.sub_apply,Pi.smul_apply,Function.comp_apply,h.two x hx,
    h _ (by linarith [P.shift_lower ht x]),smul_zero,sub_zero,smul_zero]

lemma jump_zero (h : InnerSupport f) (ht : 0 ≤ t) (hu : t ≤ 1/8) (r : ℕ)
    (x : Space I) (hx : x ∉ closedBall (0:Space I) 2) :
    jetJump f (P.travel t) r x = 0 ∧ secondJump f (P.travel t) r x = 0 := by
  rw [mem_closedBall_zero_iff] at hx
  have hx' : 5/4 < ‖x‖ := by linarith
  have hy : 5/4 < ‖x+P.travel t x‖ := by
    change 5/4 < ‖P.shift t x‖
    linarith [P.shift_lower ht x]
  simp only [jetJump,secondJump,component_d,h.jets _ x hx',h.jets _ _ hy,map_zero,
    zero_apply,sub_zero,norm_zero,and_self]

lemma finite_point (hf : ContDiff ℝ ∞ f) (ht : 0 < t) (hu : t ≤ 1/8)
    (r : ℕ) (x : Space I) :
    ‖components I (t • P.finite t f) r x‖ ≤
      (1+linCost r) * jetJump f (P.travel t) r x +
      ((1+linCost r)*t) * ‖components I f r x‖ := by
  let a := t*P.d
  let X := components I f r x
  let Y := components I f r (P.shift t x)
  have ha : 0 ≤ a := mul_nonneg ht.le P.lower
  have hb : a ≤ t := mul_le_of_le_one_right ht.le P.upper
  have hs := (power_errors ha hb (by linarith) r).1
  have hl := linCost_nn r
  have h₁ : |(1+a)^r| ≤ 1+linCost r := by
    rw [abs_of_nonneg (by positivity)]
    have hx := mul_le_of_le_one_right hl (by linarith : t ≤ 1)
    linarith [(abs_le.mp hs).2]
  have h₂ : |(1+a)-(1+a)^r| ≤ (1+linCost r)*t := by
    rw [show (1+a)-(1+a)^r = a-((1+a)^r-1) by ring]
    apply (abs_sub ..).trans
    rw [abs_of_nonneg ha]
    linarith
  rw [components_scale (P.finite_smooth hf t),P.finite_components hf,smul_inv_smul₀ ht.ne']
  change ‖(1+a) • X - (1+a)^r • Y‖ ≤ (1+linCost r)*‖Y-X‖ + _*‖X‖
  rw [show (1+a) • X - (1+a)^r • Y =
      ((1+a)-(1+a)^r) • X - (1+a)^r • (Y-X) by module]
  apply (norm_sub_le ..).trans
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,add_comm]
  exact add_le_add (mul_le_mul_of_nonneg_right h₁ (norm_nonneg _))
    (mul_le_mul_of_nonneg_right h₂ (norm_nonneg _))

lemma finite_error_point (hf : ContDiff ℝ ∞ f) (ht : 0 < t) (hu : t ≤ 1/8)
    (r : ℕ) (x : Space I) :
    ‖components I (t • (P.finite t f - P.bracket f)) r x‖ ≤
      quadCost r * t^2 * ‖components I f r x‖ +
      linCost r * t * jetJump f (P.travel t) r x +
      secondJump f (P.travel t) r x := by
  let a := t*P.d
  let X := components I f r x
  let Y := components I f r (P.shift t x)
  let Z := P.direction (components I f r) x
  have ha : 0 ≤ a := mul_nonneg ht.le P.lower
  have hb : a ≤ t := mul_le_of_le_one_right ht.le P.upper
  obtain ⟨h₁,h₂⟩ := power_errors ha hb (by linarith) r
  have hz : secondJump f (P.travel t) r x = ‖Y-X-t • Z‖ := by
    rw [secondJump,travel,Pi.smul_apply,map_smul]
    rfl
  have hc : ContDiff ℝ ∞ (P.finite t f - P.bracket f) :=
    (P.finite_smooth hf t).sub (P.bracket_smooth hf)
  rw [hz,components_scale hc,components_sub (P.finite_smooth hf t) (P.bracket_smooth hf),
    Pi.sub_apply,smul_sub,P.finite_components hf,P.bracket_components hf,smul_inv_smul₀ ht.ne']
  change ‖(1+a) • X - (1+a)^r • Y -
    t • (P.d • X - (Z + ((r:ℝ)*P.d) • X))‖ ≤ _*‖X‖ + _*‖Y-X‖ + _
  have he : (1+a) • X - (1+a)^r • Y - t • (P.d • X - (Z + ((r:ℝ)*P.d) • X)) =
      -((1+a)^r-1-(r:ℝ)*a) • X - ((1+a)^r-1) • (Y-X) - (Y-X-t • Z) := by
    unfold a
    module
  rw [he]
  apply (norm_sub_le ..).trans
  apply add_le_add _ le_rfl
  apply (norm_sub_le ..).trans
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_neg]
  exact add_le_add (mul_le_mul_of_nonneg_right h₂ (norm_nonneg _))
    (mul_le_mul_of_nonneg_right h₁ (norm_nonneg _))

end Motion
end HaefligerThurston.Factor.Concrete
