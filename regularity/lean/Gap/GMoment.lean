import Gap.GHaar
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! # Integrability of the two scalar Haar moments -/
noncomputable section
namespace Gap
open MeasureTheory
open scoped InnerProductSpace

/-- The scalar cutoff gives compact support even without a global bound on the factor. -/
theorem integrable_cut_mul {f : ℝ → ℝ} (hf : Continuous f) :
    Integrable (fun u => cut u * f u) := by
  have hc : Continuous cut := by unfold cut; fun_prop
  apply (hc.mul hf).integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-5 : ℝ)) (b := 5))
  intro u hu
  apply abs_le.mp
  by_contra! h
  have hz : cut u = 0 := max_eq_left ((min_le_right _ _).trans (sub_nonpos.mpr h.le))
  exact hu (by change cut u * f u = 0; rw [hz, zero_mul])

private theorem bilinear_integrable {v : ℝ → H} (hv : Continuous v) (x y : H) :
    Integrable (fun u => cut u * ⟪x,v u⟫_ℝ * ⟪y,v u⟫_ℝ) := by
  simp_rw [mul_assoc]
  exact integrable_cut_mul ((continuous_const.inner hv).mul (continuous_const.inner hv))

private theorem quadratic_integrable {v : ℝ → H} (hv : Continuous v) (P : Op) :
    Integrable (fun u => cut u * ⟪P (v u),v u⟫_ℝ) :=
  integrable_cut_mul ((P.continuous.comp hv).inner hv)

/-- Bilinear Haar moments are integrable for every real scale. -/
theorem C_integrable_all (N : ℝ) (x y : H) :
    Integrable (fun u => cut u * ⟪x,haarℓ N u⟫_ℝ * ⟪y,haarℓ N u⟫_ℝ) :=
  bilinear_integrable (haarℓ_continuous N) x y

/-- The analogous weighted quadratic moment works for an arbitrary bounded operator. -/
theorem C_moment_integrable_all (N : ℝ) (P : Op) :
    Integrable (fun u => cut u * ⟪P (haarℓ N u),haarℓ N u⟫_ℝ) :=
  quadratic_integrable (haarℓ_continuous N) P

theorem C_integrable {N : ℝ} (_hN : 0 < N) (x y : H) :
    Integrable (fun u => cut u * ⟪x,haarℓ N u⟫_ℝ * ⟪y,haarℓ N u⟫_ℝ) :=
  C_integrable_all N x y

theorem C_moment_integrable {N : ℝ} (_hN : 0 < N) (P : Op) :
    Integrable (fun u => cut u * ⟪P (haarℓ N u),haarℓ N u⟫_ℝ) :=
  C_moment_integrable_all N P

end Gap
