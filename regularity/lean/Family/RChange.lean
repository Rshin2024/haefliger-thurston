import Family.RLead
import Family.RMatrixDefs
import Family.RJet
import Family.CGroup
import Family.CDet
import Family.WBase
import Mathlib.MeasureTheory.Function.Jacobian

/-! Change of variables for the highest derivative, retaining the Jacobian
of the transported actor and the two polarization vectors. -/
noncomputable section
namespace HTFamily

open MeasureTheory

variable {d n : ℕ}

theorem r_dot_tensor (G : Grid d n) (z : Cell d n → Tone d) (i : Fin 2)
    (a : D d) (x : E d) (v : Tensor d) :
    dot v (G.tensor z i a x) = jac a x * ∑ j,
      G.amp * G.bump j (a x) * (z j).eval i (a x) *
        dot v (power (rR a (z j).θ x)) := by
  unfold dot Grid.tensor rR rQ
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
  ring

theorem r_lead_dot_power (g h a : D d) (θ y : E d) :
    dot (rLead g h (h⁻¹ y)) (power (rR a θ (h⁻¹ y))) =
      dot (form g y) (power (rT a h θ y)) := by
  let F := iteratedFDeriv ℝ d (fun x => Real.log |jac g x|) y
  have hy : h (h⁻¹ y) = y := h.apply_symm_apply y
  unfold rLead
  rw [hy]
  exact (r_dot_power F (fderiv ℝ (h : E d → E d) (h⁻¹ y))
    (rR a θ (h⁻¹ y))).trans
      (r_dot_power F (ContinuousLinearMap.id ℝ (E d)) (rT a h θ y)).symm

variable [NeZero d] {g h a : D d} {C₁ C₂ C₃ : ℝ}

omit [NeZero d] in
private theorem r_hasWithin (hh : ctrl C₂ h) :
    ∀ x ∈ Set.univ, HasFDerivWithinAt (h : E d → E d)
      (fderiv ℝ (h : E d → E d) x) Set.univ x :=
  fun x _ => (hh.1.regular.differentiable (by simp) x).hasFDerivAt.hasFDerivWithinAt

theorem ctrl.integral_change (hh : ctrl C₂ h) (f : Scalar d) :
    (∫ x, jac h x * f (h x)) = ∫ x, f x := by
  have he := integral_image_eq_integral_abs_det_fderiv_smul volume MeasurableSet.univ
    (r_hasWithin hh) h.injective.injOn f
  rw [Set.image_univ_of_surjective h.surjective, setIntegral_univ, setIntegral_univ] at he
  change (∫ x, f x) = ∫ x, |jac h x| • f (h x) at he
  simpa only [smul_eq_mul, abs_of_pos (hh.det_pos _)] using he.symm

theorem ctrl.integrable_change (hh : ctrl C₂ h) (f : Scalar d) :
    Integrable f ↔ Integrable (fun x => jac h x * f (h x)) := by
  have he := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume MeasurableSet.univ
    (r_hasWithin hh) h.injective.injOn f
  rw [Set.image_univ_of_surjective h.surjective, integrableOn_univ, integrableOn_univ] at he
  change Integrable f ↔ Integrable (fun x => |jac h x| • f (h x)) at he
  simpa only [smul_eq_mul, abs_of_pos (hh.det_pos _)] using he

private theorem r_change_pointwise (G : Grid d n) (z : Cell d n → Tone d) (i : Fin 2)
    (g : D d) (w : Scalar d) (hh : ctrl C₂ h) (ha : ctrl C₃ a) (y : E d) :
    jac h⁻¹ y * (w (h⁻¹ y) * dot (rLead g h (h⁻¹ y)) (G.tensor z i a (h⁻¹ y))) -
      w (h⁻¹ y) * dot (form g y) (G.tensor z i (a * h⁻¹) y) =
    w (h⁻¹ y) * jac (a * h⁻¹) y * ∑ j,
      G.amp * G.bump j ((a * h⁻¹) y) * (z j).eval i ((a * h⁻¹) y) *
        (dot (form g y) (power (rT a h (z j).θ y)) -
         dot (form g y) (power (rR (a * h⁻¹) (z j).θ y))) := by
  rw [r_dot_tensor, r_dot_tensor, jac_mul ha hh.inv]
  simp only [Equiv.Perm.mul_apply, r_lead_dot_power, mul_sub, Finset.sum_sub_distrib]
  ring

/-- Change variables in the leading term of the oscillation rule.
The contribution at the transported map is subtracted in the new coordinates. -/
theorem r_change (G : Grid d n) (z : Cell d n → Tone d) (i : Fin 2)
    {w : Scalar d} (_hg : ctrl C₁ g) (hh : ctrl C₂ h) (ha : ctrl C₃ a)
    (hL : Integrable (fun x => w x * dot (rLead g h x) (G.tensor z i a x)))
    (hR : Integrable (fun y => w (h⁻¹ y) * dot (form g y) (G.tensor z i (a * h⁻¹) y))) :
    (∫ x, w x * dot (rLead g h x) (G.tensor z i a x)) -
      (∫ y, w (h⁻¹ y) * dot (form g y) (G.tensor z i (a * h⁻¹) y)) =
    ∫ y, w (h⁻¹ y) * jac (a * h⁻¹) y * ∑ j,
      G.amp * G.bump j ((a * h⁻¹) y) * (z j).eval i ((a * h⁻¹) y) *
        (dot (form g y) (power (rT a h (z j).θ y)) -
         dot (form g y) (power (rR (a * h⁻¹) (z j).θ y))) := by
  rw [← hh.inv.integral_change (fun x => w x * dot (rLead g h x) (G.tensor z i a x)),
      ← integral_sub ((hh.inv.integrable_change _).mp hL) hR]
  exact integral_congr_ae (Filter.Eventually.of_forall (r_change_pointwise G z i g w hh ha))

end HTFamily
