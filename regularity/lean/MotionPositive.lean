import MotionRatio
import FourierVerticalPlacement

/-! A small derivative suffices for positivity, with no bound on
the size of the constant translation. -/
noncomputable section
namespace HaefligerThurston.Motion
open Rapid Filter Real Set Metric ThinArray ThinArray.Internal
open scoped ContDiff RealInnerProductSpace
variable {I E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : I → E → F} {u : I → E → E} {a : Weight I} {n : ℕ} {b c : ℝ}

open AffinePlot.Sheets

theorem positive [FiniteDimensional ℝ E] {v : E→E} (h : ContDiff ℝ ∞ v)
    (u : ∀ x, ‖fderiv ℝ v x‖ ≤ 1/8) : AffinePlot.Sheets.Positive (id+v) := by
  intro x
  let F := fun t : ℝ => id + t • v
  let d := fun t : ℝ => (fderiv ℝ (F t) x).det
  have hs (t : ℝ) : ContDiff ℝ ∞ (F t) := contDiff_id.add (contDiff_const.smul h)
  have he (t : ℝ) : fderiv ℝ (F t) x =
      fderiv ℝ id x + t • fderiv ℝ v x := by
    have h' := h.differentiable (by simp) x
    unfold F
    rw [fderiv_add differentiableAt_id (h'.const_smul _),fderiv_const_smul h']
  have hd : Continuous d :=
    ContinuousLinearMap.continuous_det.comp (show Continuous (fun t => fderiv ℝ (F t) x) by
      simp_rw [he];exact continuous_const.add (continuous_id.smul continuous_const))
  have h₀ : d 0=1 := by simp only [d,F,zero_smul,add_zero];exact det_id x
  have h₁ : d 1=(fderiv ℝ (id+v) x).det := by simp [d,F]
  by_contra! n
  have e : (0:ℝ) ∈ Set.Icc (d 1) (d 0) := by rw [h₀,h₁];exact ⟨n,zero_le_one⟩
  obtain ⟨t,ht,eq⟩ := intermediate_value_Icc' zero_le_one hd.continuousOn e
  have h' : ContDiff ℝ ∞ (t • v) := contDiff_const.smul h
  have small (z : E) : ‖fderiv ℝ (t • v) z‖ ≤ 1/2 := by
    rw [fderiv_const_smul (h.differentiable (by simp) _),norm_smul,Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans ((u _).trans (by norm_num))
  obtain ⟨w,_,a,b⟩ := ThinArray.Slit.Analysis.single h' small
  have g : w.symm ∘ F t = id := by
    have f : F t = ⇑w := (funext b).symm
    rw [f];exact funext fun _ => w.symm_apply_apply _
  have f := det_product a (hs t) x
  rw [g,det_id,show (fderiv ℝ (F t) x).det = 0 from eq,mul_zero] at f
  exact one_ne_zero f

end HaefligerThurston.Motion
