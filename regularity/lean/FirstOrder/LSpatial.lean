import FirstOrder.LTemplateData
import FiniteCritical.PackInverse

/-!
# Joint displacement bounds and spatial slices in differentiability order one

The product norm is the maximum norm. Inserting zero as time component,
fixing the time input and projecting to a spatial output preserve the
bounds with constant one.
-/

noncomputable section
namespace HTFirst.Local
open FiniteTransport FiniteOrderTools
open scoped ContDiff

variable {n : ℕ} {a : ℝ}

/-- A displacement of the spatial variable gives a spacetime displacement
with the same joint C¹ bound. -/
theorem Jets.size {f : Field n} (h : Jets f a) (hf : ContDiff ℝ 1 f) :
    Rapid.Size (fun p : ℝ × E n => ((0:ℝ),f p)) 1 a := by
  intro p i hi
  have h₀ : 0 ≤ a := (norm_nonneg _).trans (h p).1
  rcases show i = 0 ∨ i = 1 by omega with rfl|rfl
  · rw [norm_iteratedFDeriv_zero,Prod.norm_mk,norm_zero]
    exact max_le h₀ (h p).1
  have hD := (hf.differentiable (by simp) p).hasFDerivAt
  have hg := (hasFDerivAt_const (𝕜:=ℝ) (0:ℝ) p).prodMk hD
  rw [norm_iteratedFDeriv_one,hg.fderiv]
  apply ContinuousLinearMap.opNorm_le_bound _ h₀
  intro v
  rw [ContinuousLinearMap.prod_apply,zero_apply,Prod.norm_mk,
    norm_zero,max_eq_right (norm_nonneg _)]
  exact ContinuousLinearMap.le_of_opNorm_le _ (h p).2 v

/-- The derivative of a spatial slice minus the identity is obtained by
inserting a spatial tangent vector into the displacement derivative and
projecting its result onto the spatial coordinates. -/
theorem near_of_size {T : Equiv.Perm (ℝ × E n)} (h : Rapid.Size (Critical.Pack.disp T) 1 a)
    (hT : ContDiff ℝ 1 (T : ℝ × E n → ℝ × E n)) (t : ℝ) :
    Near (fun x : E n => (T (t,x)).2) a := by
  intro x
  have hD := hT.differentiable (by simp) (t,x)
  have hs := (hD.hasFDerivAt.comp x (f := fun y : E n => (t,y))
    (hasFDerivAt_prodMk_right t x)).snd
  have hl := h (t,x) 1 le_rfl
  rw [norm_iteratedFDeriv_one,Critical.Pack.disp,fderiv_sub hD differentiableAt_id,
    fderiv_id] at hl
  simp only [Function.comp_apply] at hs
  rw [hs.fderiv]
  apply ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans hl)
  intro v
  have hv := ContinuousLinearMap.le_of_opNorm_le _ hl ((0:ℝ),v)
  rw [Prod.norm_mk (0:ℝ) v, norm_zero, max_eq_right (norm_nonneg _)] at hv
  exact (norm_snd_le _).trans hv

#print axioms Jets.size
#print axioms near_of_size

end HTFirst.Local
