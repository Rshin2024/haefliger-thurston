import FiniteCritical.Pack
import FiniteCritical.Calculus
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Tactic.Abel

/-!
# Invertibility for finite differentiability
The displacement bound through order r controls the global Lipschitz constant.
The inverse estimates below use the finite-order chain rule of Calculus.
-/

noncomputable section
namespace Critical.Pack
open Equiv Set
open scoped ContDiff NNReal
open FiniteOrderTools

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℕ} {C : ℝ} {u : E → E} {g : Perm E}

theorem size_iff : Size r C u ↔ Rapid.Size u r C :=
  ⟨fun h x k hk => h k hk x, fun h k hk x => h x k hk⟩

omit [NormedSpace ℝ E] in
theorem perm_eq_add_disp (g : Perm E) (x : E) : g x = x + disp g x := by
  change g x = x + (g x - x)
  abel

variable [CompleteSpace E] [Nontrivial E]

/-- A finite-order analogue of the perturbation lemma from FactorLocal. -/
theorem small_perm (hr : 1 ≤ r) (hu : ContDiff ℝ r u) (hb : Rapid.Size u r C)
    (hs : C < 1) :
    ∃ T : Perm E, disp T = u ∧ ContDiff ℝ r (T : E → E) ∧
      ContDiff ℝ r ((T⁻¹ : Perm E) : E → E) := by
  have hdu := hu.differentiable (by exact_mod_cast (show r ≠ 0 by omega))
  let K : ℝ≥0 := ⟨C,(hb 0).nonneg⟩
  have hk : K < 1 := hs
  have hd (x : E) : ‖fderiv ℝ u x‖₊ ≤ K := by
    change ‖fderiv ℝ u x‖ ≤ C
    rw [← norm_iteratedFDeriv_one]
    exact hb x 1 hr
  have hLip := lipschitzWith_of_nnnorm_fderiv_le hdu hd
  let f := fun x => x + u x
  let e := ContinuousLinearEquiv.refl ℝ E
  have ha : ApproximatesLinearOn f (e : E →L[ℝ] E) univ K := by
    intro x _ y _
    change ‖x + u x - (y + u y) - (x-y)‖ ≤ _
    rw [show x + u x - (y + u y) - (x-y) = u x - u y by abel]
    exact hLip.norm_sub_le _ _
  have hsmall : Subsingleton E ∨ K < ‖(e.symm : E →L[ℝ] E)‖₊⁻¹ := by
    right
    change K < ‖ContinuousLinearMap.id ℝ E‖₊⁻¹
    rwa [ContinuousLinearMap.nnnorm_id, inv_one]
  let H := ha.toHomeomorph f hsmall
  have hD (x : E) : ∃ A : E ≃L[ℝ] E, HasFDerivAt (⇑H) (A : E →L[ℝ] E) x := by
    have hn : ‖-fderiv ℝ u x‖ < 1 := by
      rw [norm_neg]
      exact (show ‖fderiv ℝ u x‖₊ < 1 from (hd x).trans_lt hk)
    have hi : IsUnit (1 + fderiv ℝ u x) := by
      simpa only [sub_neg_eq_add] using isUnit_one_sub_of_norm_lt_one hn
    refine ⟨ContinuousLinearEquiv.ofUnit hi.unit, ?_⟩
    change HasFDerivAt (⇑H) hi.unit.val x
    rw [hi.unit_spec]
    exact (hasFDerivAt_id x).add (hdu x).hasFDerivAt
  choose A hA using hD
  have hf : ContDiff ℝ r (⇑H) := contDiff_id.add hu
  exact ⟨H.toEquiv,funext fun x => add_sub_cancel_left x _,hf,H.contDiff_symm hA hf⟩

theorem inv_regular (hr : 1 ≤ r) (hg : ContDiff ℝ r (g : E → E))
    (hb : Rapid.Size (disp g) r C) (hs : C < 1) :
    ContDiff ℝ r ((g⁻¹ : Perm E) : E → E) := by
  have hu : ContDiff ℝ r (disp g) := hg.sub contDiff_id
  obtain ⟨T,hT,_,h⟩ := small_perm hr hu hb hs
  have he : T = g := by
    ext x
    rw [perm_eq_add_disp T x, hT, ← perm_eq_add_disp]
  rwa [he] at h

theorem inv_bound (hr : 1 ≤ r) (hg : ContDiff ℝ r (g : E → E))
    (hb : Rapid.Size (disp g) r C) (hs : 2 * Calculus.cost r * C ≤ 1) :
    Rapid.Size (disp g⁻¹) r (2 * Calculus.cost r * C) := by
  have hs' : C < 1 := by
    have he := mul_le_mul_of_nonneg_right (Calculus.cost_ge r) (hb 0).nonneg
    linarith
  exact Calculus.inverse hg (inv_regular hr hg hb hs') g.apply_symm_apply hb hs

end Critical.Pack
