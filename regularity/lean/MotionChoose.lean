import MotionFrame

/-! Simultaneous calibrated choices for a family of unit directions. -/
noncomputable section
namespace HaefligerThurston.Motion
open Rapid Filter Real Set Metric ThinArray ThinArray.Internal
open scoped ContDiff RealInnerProductSpace
variable {I E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : I → E → F} {u : I → E → E} {a : Weight I} {n : ℕ} {b c : ℝ}

open Smooth Fourier Fourier.Slot
open Module
variable {ι : Type} [Fintype ι] [DecidableEq ι]
    [FiniteDimensional ℝ F]

variable {o : ι} {q : Charts I (Space ι) F}

omit [FiniteDimensional ℝ F] in
lemma rotation (u : Axis ι) (o : ι) (e : Space ι ≃L[ℝ] ℝ × F) (L : Across o ≃L[ℝ] F) :
    ∃ f : Space ι ≃ₗᵢ[ℝ] Space ι,
      (f u.vector = (Boxes.target o).vector ∨ f (-u.vector) = (Boxes.target o).vector) ∧
      0 < det ((f.toContinuousLinearEquiv.trans (extend o L)).trans e.symm) := by
  let A := ((Boxes.turn u o).toContinuousLinearEquiv.trans (extend o L)).trans e.symm
  rcases (det_ne A).lt_or_gt with h|h
  · refine ⟨(flip u).trans (Boxes.turn u o),Or.inr (sent_flip o u),?_⟩
    change 0 < det ((flip u).toContinuousLinearEquiv.trans A)
    rw [det_mul,flip_det,mul_neg_one]
    exact neg_pos.mpr h
  exact ⟨Boxes.turn u o,Or.inl (Boxes.sends ..),h⟩

theorem frames (U : I → Axis ι) (o : ι) (e : Space ι ≃L[ℝ] ℝ × F) :
    ∃ c : Charts I (Space ι) F, Positive c e ∧ Aligned c U := by
  obtain ⟨L⟩ := perpendicular o e
  choose T b h using fun i => rotation (U i) o e L
  let A := extend o L
  let C := max 1 (max ‖A.toContinuousLinearMap‖ ‖A.symm.toContinuousLinearMap‖)
  have cn : 0≤C := zero_le_one.trans (le_max_left _ _)
  let c : Charts I (Space ι) F := {
    frame i := (T i).toContinuousLinearEquiv.trans A
    C := C
    ample := le_max_left _ _
    out i := by
      apply ContinuousLinearMap.opNorm_le_bound _ cn
      intro z
      exact (A.toContinuousLinearMap.le_opNorm (T i z)).trans
        (by rw [(T i).norm_map]; exact mul_le_mul_of_nonneg_right
              ((le_max_left ..).trans (le_max_right ..)) (norm_nonneg _))
    back i := by
      apply ContinuousLinearMap.opNorm_le_bound _ cn
      intro z
      change ‖(T i).symm (A.symm z)‖ ≤ C*‖z‖
      rw [(T i).symm.norm_map]
      exact A.symm.toContinuousLinearMap.le_of_opNorm_le
        ((le_max_right ..).trans (le_max_right ..)) _ }
  have w (i) : T i (c.axis i 1) = (Boxes.target o).vector := by
    apply A.injective
    exact ((c.frame i).apply_symm_apply (1,0)).trans (from_axis L).symm
  refine ⟨c,h,⟨?_,?_⟩⟩
  · intro i
    exact (b i).imp (fun q => (T i).injective ((w i).trans q.symm))
      (fun q => (T i).injective ((w i).trans q.symm))
  · intro i x
    rw [←(T i).inner_map_map (c.axis i 1) x,w i]
    exact along L (T i x)

end HaefligerThurston.Motion
