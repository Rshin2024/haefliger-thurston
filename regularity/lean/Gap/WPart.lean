import Gap.WPartSlice
import Gap.WScalar
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! Partial pairing with one localized scalar test, leaving the other coordinates free. -/
noncomputable section
namespace Gap.W
open MeasureTheory Filter

variable {δ e : ℝ} (S : ScalarData δ e) (l : S.J) {n : ℕ} {f : X (n+1) → ℝ}

lemma v_compact : HasCompactSupport (v S l) := by
  apply HasCompactSupport.intro (isCompact_Icc (a := (-3:ℝ)) (b := 3))
  intro x hx
  exact v_off S l (le_of_not_gt fun h => hx (abs_le.mp h.le))

lemma part_integrable (hf : Continuous f) (hfc : HasCompactSupport f) (y : X n) :
    Integrable (fun t : ℝ => v S l t * f (Fin.cons t y)) := by
  obtain ⟨C,hC⟩ := f_bound hf hfc
  exact (v_int S l).mul_bdd (c := C) (f_cont_left hf y).aestronglyMeasurable
    (Eventually.of_forall fun t => hC (Fin.cons t y))

lemma part_cont (hf : Continuous f) (hfc : HasCompactSupport f) :
    Continuous (part S l f) := by
  obtain ⟨C,hC⟩ := f_bound hf hfc
  refine continuous_of_dominated (F := fun y t => v S l t * f (Fin.cons t y))
    (fun y => (part_integrable S l hf hfc y).aestronglyMeasurable) ?_
    ((v_int S l).norm.mul_const C) ?_
  · intro y
    apply Eventually.of_forall
    intro t
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)
  · exact Eventually.of_forall fun t => continuous_const.mul (f_cont_right hf t)

lemma part_compact (hfc : HasCompactSupport f) : HasCompactSupport (part S l f) := by
  have hc : Continuous (fun z : X (n+1) => fun i : Fin n => z i.succ) :=
    continuous_pi fun i => continuous_apply i.succ
  apply HasCompactSupport.intro (hfc.isCompact.image hc)
  intro y hy
  have h (t : ℝ) : f (Fin.cons t y) = 0 := by
    by_contra hn
    exact hy ⟨Fin.cons t y, subset_tsupport _ hn, by funext i; simp⟩
  simp [part, h]

lemma part_int (hf : Continuous f) (hfc : HasCompactSupport f) :
    Integrable (part S l f) :=
  (part_cont S l hf hfc).integrable_of_hasCompactSupport (part_compact S l hfc)

/-- The partial pairing commutes with the finite average in the remaining coordinates. -/
lemma part_rest (hf : Continuous f) (hfc : HasCompactSupport f) (y : X n) :
    (∫ t : ℝ, v S l t * rest S f t y) = trf S n (part S l f) y := by
  let a (i : Fin n → S.I) := ∏ j, cf S (i j) (y j)
  let z (i : Fin n → S.I) : X n := fun j => raw (S.A (i j)) (y j)
  have he (t : ℝ) : v S l t * rest S f t y =
      ∑ i : Fin n → S.I, a i * (v S l t * f (Fin.cons t (z i))) := by
    rw [rest, trf, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
  simp_rw [he]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i _
    rw [integral_const_mul]
    rfl
  · intro i _
    exact (part_integrable S l hf hfc (z i)).const_mul (a i)

end Gap.W
