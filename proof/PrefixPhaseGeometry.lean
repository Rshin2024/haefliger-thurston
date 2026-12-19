import PrefixPhaseLift
/-!
# Uniform lower bound for the gradient of the normalized phase

Test against the inverse derivative applied to the output unit frequency.
The factor of two in the separation of frequencies leaves a strict margin.
-/
noncomputable section
namespace HaefligerThurston.Prefix.Phase.Lift
open Smooth Evaluation
open scoped Topology ContDiff RealInnerProductSpace
variable {ι : Type} [Fintype ι] [DecidableEq ι] {b : Frame ι} (Y : Lift b)
  {A : ℝ} {k u : Space ι}

def phase (k u : Space ι) : Fun ι :=
  ⟨fun x => ⟪k,x⟫ - ⟪u,Y.h x⟫,
    (innerSL ℝ k).contDiff.sub ((innerSL ℝ u).contDiff.comp Y.smooth)⟩

def grad (k u : Space ι) (i : ι) := d i (Y.phase k u)

omit [DecidableEq ι] in
lemma phase_derivative (k u x v : Space ι) :
    fderiv ℝ (Y.phase k u).val x v = ⟪k,v⟫ - ⟪u, fderiv ℝ Y.h x v⟫ := by
  have e := (innerSL ℝ k).hasFDerivAt (x:=x) |>.sub
    ((innerSL ℝ u).hasFDerivAt.comp x (Y.smooth.differentiable (by simp) x).hasFDerivAt)
  exact congrArg (fun t : Space ι →L[ℝ] ℝ => t v) e.fderiv

lemma grad_formula (k u : Space ι) (i : ι) :
    Y.grad k u i = K ι (k i) - ∑ j, K ι (u j) * Y.J j i := by
  apply Subtype.ext;funext x
  change fderiv ℝ (Y.phase k u).val x (unit i) =
    value x (K ι (k i) - ∑ j, K ι (u j) * Y.J j i)
  rw [phase_derivative,map_sub,value_K,map_sum]
  have e : ⟪k,unit i⟫ = k i := by rw [real_inner_comm,unit,EuclideanSpace.inner_single_left];simp
  rw [e]
  simp only [PiLp.inner_apply,Real.inner_apply,map_mul,value_K,J_apply]

lemma grad_per (k u : Space ι) (i : ι) : Per b (Y.grad k u i) := by
  intro v x
  change fderiv ℝ (Y.phase k u).val _ _ = fderiv ℝ (Y.phase k u).val _ _
  rw [phase_derivative,phase_derivative,Y.derivative_periodic v x]

lemma grad_pair (k u x v : Space ι) :
    ⟪vector (Y.grad k u) x,v⟫ = ⟪k,v⟫ - ⟪u, fderiv ℝ Y.h x v⟫ := by
  rw [← phase_derivative]
  conv_rhs => rw [←basis_repr v,map_sum]
  simp only [PiLp.inner_apply,Real.inner_apply,vector_value,map_smul,smul_eq_mul]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

lemma square_is (k u x : Space ι) :
    value x (square (Y.grad k u)) = ‖vector (Y.grad k u) x‖^2 := by
  rw [←real_inner_self_eq_norm_sq]
  simp only [square,map_sum,map_mul,PiLp.inner_apply,Real.inner_apply,vector_value]

omit [DecidableEq ι] in
lemma inverse (x v : Space ι) :
    fderiv ℝ Y.h x (fderiv ℝ Y.h.symm (Y.h x) v) = v := by
  have he := (Y.smooth.differentiable (by simp) _).hasFDerivAt.comp
    (f:=Y.h.symm) (Y.h x) (Y.backward.differentiable (by simp) _).hasFDerivAt
  rw [show (⇑Y.h ∘ ⇑Y.h.symm) = id from funext Y.h.apply_symm_apply,
    Homeomorph.symm_apply_apply] at he
  exact congrArg (fun L : Space ι →L[ℝ] Space ι => L v) (he.unique (hasFDerivAt_id _))

theorem lower (hA : 1 ≤ A) (hu : ‖u‖ = 1) (hk : ‖k‖ * A ≤ 1/2)
    (hi : ∀ x, ‖fderiv ℝ Y.h.symm x‖ ≤ A) (x : Space ι) :
    (4*A^2)⁻¹ ≤ value x (square (Y.grad k u)) := by
  let v := fderiv ℝ Y.h.symm (Y.h x) u
  have hv : ‖v‖ ≤ A := by
    apply ((fderiv ℝ Y.h.symm _).le_opNorm u).trans
    rw [hu,mul_one];exact hi _
  have e := Y.grad_pair k u x v
  have ev : fderiv ℝ Y.h x v = u := Y.inverse _ _
  rw [ev,real_inner_self_eq_norm_sq,hu,one_pow] at e
  have ha := ((abs_real_inner_le_norm k v).trans
    (mul_le_mul_of_nonneg_left hv (norm_nonneg _))).trans hk
  have hb := (abs_real_inner_le_norm (vector (Y.grad k u) x) v).trans
    (mul_le_mul_of_nonneg_left hv (norm_nonneg _))
  have he : (1:ℝ)/2 ≤ ‖vector (Y.grad k u) x‖ * A := by
    linarith [(abs_le.mp ha).2,(abs_le.mp hb).1]
  rw [Y.square_is,inv_le_iff_one_le_mul₀ (by positivity)]
  have ep := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) he 2
  linarith

end HaefligerThurston.Prefix.Phase.Lift
