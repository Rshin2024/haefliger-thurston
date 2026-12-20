import Orbit.CDet
import Orbit.CGroup
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Jacobian substitution for uniformly controlled permutations

Use positivity of the determinant to remove absolute values in the
Lebesgue change of variables theorem. The integral identities also
apply without an integrability premise.
-/
noncomputable section
namespace HTOrbit
open MeasureTheory

variable {d : Shape} {C₂ : ℝ} {h : D d}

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

theorem uniformD.change {g : Maps d} (hg : uniformD g) (m : ℕ) (f : Scalar d) :
    (∫ x, jac (g m) x * f (g m x)) = ∫ x, f x := by
  obtain ⟨_,_,h⟩ := hg
  exact (h m).integral_change f

theorem uniformD.integrable_change {g : Maps d} (hg : uniformD g) (m : ℕ) (f : Scalar d) :
    Integrable f ↔ Integrable (fun x => jac (g m) x * f (g m x)) := by
  obtain ⟨_,_,h⟩ := hg
  exact (h m).integrable_change f

variable {s : Set (E d)}

/-- Substitution on a measurable set, including nonsymmetric regions. -/
theorem ctrl.setIntegral_change (hh : ctrl C₂ h) (hs : MeasurableSet s) (f : Scalar d) :
    (∫ x in s, jac h x * f (h x)) = ∫ y in h '' s, f y := by
  have hd : ∀ x ∈ s, HasFDerivWithinAt (h : E d → E d)
      (fderiv ℝ (h : E d → E d) x) s x :=
    fun x _ => (hh.1.regular.differentiable (by simp) x).hasFDerivAt.hasFDerivWithinAt
  have he := integral_image_eq_integral_abs_det_fderiv_smul volume hs hd h.injective.injOn f
  change (∫ x in h '' s, f x) = ∫ x in s, |jac h x| • f (h x) at he
  simpa only [smul_eq_mul, abs_of_pos (hh.det_pos _)] using he.symm

theorem ctrl.integrableOn_change (hh : ctrl C₂ h) (hs : MeasurableSet s) (f : Scalar d) :
    IntegrableOn f (h '' s) ↔ IntegrableOn (fun x => jac h x * f (h x)) s := by
  have hd : ∀ x ∈ s, HasFDerivWithinAt (h : E d → E d)
      (fderiv ℝ (h : E d → E d) x) s x :=
    fun x _ => (hh.1.regular.differentiable (by simp) x).hasFDerivAt.hasFDerivWithinAt
  have he := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hs hd h.injective.injOn f
  change IntegrableOn f (h '' s) ↔ IntegrableOn (fun x => |jac h x| • f (h x)) s at he
  simpa only [smul_eq_mul, abs_of_pos (hh.det_pos _)] using he

/-- On a common support the domain is unchanged. -/
theorem ctrl.change_on (hh : ctrl C₂ h) (hs : MeasurableSet s)
    (fixed : Critical.Shift.Supported s h) (f : Scalar d) :
    (∫ x in s, jac h x * f (h x)) = ∫ x in s, f x := by
  have him : h '' s = s := by
    apply Set.Subset.antisymm
    · rintro _ ⟨x,hx,rfl⟩
      exact fixed.maps hx
    · intro x hx
      exact ⟨h.symm x, fixed.inv.maps hx, h.apply_symm_apply x⟩
  rw [hh.setIntegral_change hs f, him]

theorem uniformD.change_on {g : Maps d} (hg : uniformD g) (m : ℕ) (hs : MeasurableSet s)
    (fixed : Critical.Shift.Supported s (g m)) (f : Scalar d) :
    (∫ x in s, jac (g m) x * f (g m x)) = ∫ x in s, f x := by
  obtain ⟨_,_,h⟩ := hg
  exact (h m).change_on hs fixed f

end HTOrbit
