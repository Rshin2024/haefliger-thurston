import FourierVerticalLink
/-!
# Spectral compression and its inverse preserve orientation
-/
noncomputable section
namespace HaefligerThurston.Fourier.Vertical
open Filter Real Smooth AffinePlot AffinePlot.Sheets Prefix.Phase
open scoped Classical Topology ContDiff RealInnerProductSpace
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open ThinArray ThinArray.Slit Slot Slot.Boxes
variable {ι I : Type} [Fintype ι] {n r m k b : ℕ}
    {A B C : ℕ→ℝ} {d δ ε ρ : ℝ} {a : Weight I}

namespace Spectral
open Paths.Spectrum

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {x y : Paths.Spectrum.Chart I E}

lemma frame_square (a : Realized x) :
    ∃ L : E→L[ℝ]E, ⇑(Paths.Spectrum.frame x) = L ∘ L := by
  obtain ⟨vs,h,k⟩ := a
  let f := fun U => exp (-x.log U/2)
  refine ⟨decode f,?_⟩
  have t := k.function (fun u => exp (-u/2))
  have b : (fun U => exp (-x.log U))=f*f := by
    funext U
    rw [Pi.mul_apply,show f U=exp (-x.log U/2) from rfl,←exp_add,add_halves]
  funext z
  rw [frame_apply ⟨vs,h,k⟩,Paths.Spectrum.shrink,b,decode_mul h t t]
  rfl

lemma positive (a : Realized x) : AffinePlot.Sheets.Positive (Paths.Spectrum.frame x) := by
  intro z
  have k : ⇑(Paths.Spectrum.frame x).symm ∘ Paths.Spectrum.frame x = id :=
    funext (Paths.Spectrum.frame x).symm_apply_apply
  have h := det_product (Paths.Spectrum.frame x).symm.contDiff (Paths.Spectrum.frame x).contDiff z
  rw [k,det_id] at h
  have u : 0 ≠ (fderiv ℝ (Paths.Spectrum.frame x) z).det := by
    intro e
    rw [←e,mul_zero] at h
    exact one_ne_zero h
  apply lt_of_le_of_ne _ u
  obtain ⟨L,v⟩ := frame_square a
  rw [v,det_product (L.contDiff) (L.contDiff),L.fderiv,L.fderiv]
  exact mul_self_nonneg _

lemma inverse (a : Realized x) : AffinePlot.Sheets.Positive (Paths.Spectrum.frame x).symm :=
  (positive a).inv (Paths.Spectrum.frame x).contDiff (Paths.Spectrum.frame x).symm.contDiff
    (funext (Paths.Spectrum.frame x).apply_symm_apply)

lemma direction {V : I→Paths.Spectrum.Space E} {xs : List I} {l r : ℝ}
    (b : EdgeData V xs l r x y) {v : E} (h : v∈block x) (z : E) :
    ⟪v,ratio x y z⟫=exp (lambda x-lambda y)*⟪v,z⟫ := by
  have e := b.start.direction h ((Paths.Spectrum.frame x).symm z)
  rw [ContinuousLinearEquiv.apply_symm_apply] at e
  change ⟪v,Paths.Spectrum.frame y _⟫=_
  rw [b.finish.direction (b.blocks h),e,←mul_assoc,←exp_add]
  congr 2
  ring

end Spectral

end HaefligerThurston.Fourier.Vertical
