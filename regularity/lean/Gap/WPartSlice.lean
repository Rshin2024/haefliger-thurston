import Gap.WCore
import Mathlib.Analysis.Normed.Group.Bounded

/-! Coordinate slices of a continuous compactly supported function. -/
noncomputable section
namespace Gap.W
open MeasureTheory

variable {n : ℕ} {f : X (n+1) → ℝ}

lemma f_cont_pair (hf : Continuous f) :
    Continuous (fun z : ℝ × X n => f (Fin.cons z.1 z.2)) := by
  apply hf.comp
  apply continuous_pi
  intro j
  cases j using Fin.cases with
  | zero => exact continuous_fst
  | succ i => exact (continuous_apply i).comp continuous_snd

lemma f_cont_left (hf : Continuous f) (y : X n) :
    Continuous (fun t : ℝ => f (Fin.cons t y)) :=
  (f_cont_pair hf).comp (continuous_id.prodMk continuous_const)

lemma f_cont_right (hf : Continuous f) (t : ℝ) :
    Continuous (fun y : X n => f (Fin.cons t y)) :=
  (f_cont_pair hf).comp (continuous_const.prodMk continuous_id)

lemma f_compact_left (hfc : HasCompactSupport f) (y : X n) :
    HasCompactSupport (fun t : ℝ => f (Fin.cons t y)) := by
  apply HasCompactSupport.intro (hfc.isCompact.image (continuous_apply 0))
  intro t ht
  by_contra h
  exact ht ⟨Fin.cons t y, subset_tsupport _ h, rfl⟩

lemma f_compact_right (hfc : HasCompactSupport f) (t : ℝ) :
    HasCompactSupport (fun y : X n => f (Fin.cons t y)) := by
  have hc : Continuous (fun z : X (n+1) => fun i : Fin n => z i.succ) :=
    continuous_pi fun i => continuous_apply i.succ
  apply HasCompactSupport.intro (hfc.isCompact.image hc)
  intro y hy
  by_contra h
  exact hy ⟨Fin.cons t y, subset_tsupport _ h, by funext i; simp⟩

lemma f_bound {f : X n → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f) :
    ∃ C : ℝ, ∀ y, ‖f y‖ ≤ C := by
  obtain ⟨C,hC,hub⟩ := (hfc.isCompact.image hf).isBounded.exists_pos_norm_le
  refine ⟨C, fun y => ?_⟩
  by_cases h : f y = 0
  · rw [h, norm_zero]
    exact hC.le
  · exact hub (f y) ⟨y,subset_tsupport _ h,rfl⟩

end Gap.W
