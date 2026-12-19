import HigherRealTorusVary
import EvaluationPostPass

/-! The finite high-pass correction of a compact average is local
on the scale of its smoothing radius and preserves every period. -/

noncomputable section
namespace HaefligerThurston.Post.Device
open MeasureTheory Set Metric Smooth Prefix.Phase

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X] (P : Device X) {f g : X → X}
  {x : X} {N : ℝ}

lemma avg_local (hN : 0 < N) (he : ∀ y, dist y x ≤ N⁻¹ → f y = g y) :
    P.avg N f x = P.avg N g x := by
  unfold avg Factor.Kernel.blur
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun v => by
    dsimp only
    by_cases h : 1 < ‖v‖
    · rw [P.support _ h,zero_smul,zero_smul]
    · rw [he (x+N⁻¹ • v) (by
        rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hN)]
        exact mul_le_of_le_one_right (inv_pos.mpr hN).le (le_of_not_gt h))])

lemma residual_local (hN : 0 < N) (m : ℕ)
    (he : ∀ y, dist y x ≤ m*N⁻¹ → f y = g y) :
    P.residual N m f x = P.residual N m g x := by
  induction m generalizing f g with
  | zero => exact he x (by simp)
  | succ m ih =>
    rw [residual,residual]
    apply ih
    intro z hz
    have he' (y) (hy : dist y z ≤ N⁻¹) : f y = g y := by
      apply he
      rw [Nat.cast_succ,add_mul,one_mul]
      linarith [dist_triangle y z x]
    rw [Pi.sub_apply,Pi.sub_apply,he' z (by rw [dist_self];positivity),P.avg_local hN he']

lemma filter_local (u : Width.Param) (m : ℕ)
    (he : ∀ y, dist y x ≤ 1 → f y = g y) : P.filterMap m u f x = P.filterMap m u g x := by
  have ha : (m:ℝ)*(frequency m u)⁻¹ ≤ 1 := (freq_sum _ _).trans u.property.2
  rw [filterMap,filterMap,restore,restore,Pi.sub_apply,Pi.sub_apply,he x (by simp),
    P.residual_local (freq_pos m u) m (fun z hz => he _ (hz.trans ha))]

lemma avg_period (h : ∀ y, f (x+y) = f y) (N : ℝ) (y : X) :
    P.avg N f (x+y) = P.avg N f y := by
  unfold avg Factor.Kernel.blur
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun z => by dsimp only; rw [add_assoc,h]

lemma residual_period (h : ∀ y, f (x+y) = f y) (N : ℝ) (m : ℕ) (y : X) :
    P.residual N m f (x+y) = P.residual N m f y := by
  induction m generalizing f with
  | zero => exact h y
  | succ m ih =>
    rw [residual]
    exact ih (fun z => by rw [Pi.sub_apply,Pi.sub_apply,h,P.avg_period h])

lemma filter_period (h : ∀ y, f (x+y) = f y) (m : ℕ) (u : Width.Param) (y : X) :
    P.filterMap m u f (x+y) = P.filterMap m u f y := by
  rw [filterMap,restore,Pi.sub_apply,Pi.sub_apply,h,P.residual_period h]

end HaefligerThurston.Post.Device
