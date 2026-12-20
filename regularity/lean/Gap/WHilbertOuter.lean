import Gap.WCore

/-! The output localization in the real coordinate Hilbert space. -/
noncomputable section
namespace Gap.W
open MeasureTheory Metric

variable {n : ℕ}

private def outerVec (z : Hn n) : Hn n :=
  ((Lp.memLp z).indicator (isClosed_closedBall (x := (0 : E n)) (ε := 9/4)).measurableSet).toLp _

private lemma outerVec_ae (z : Hn n) :
    (outerVec z : E n → ℝ) =ᵐ[volume] (closedBall (0 : E n) (9/4)).indicator (z : E n → ℝ) :=
  ((Lp.memLp z).indicator isClosed_closedBall.measurableSet).coeFn_toLp

private lemma outerVec_le (z : Hn n) : ‖outerVec z‖ ≤ ‖z‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [outerVec_ae z] with x hx
  rw [hx]
  by_cases h : x ∈ closedBall (0 : E n) (9/4) <;> simp [h]

private def outerLinear (n : ℕ) : Hn n →ₗ[ℝ] Hn n where
  toFun := outerVec
  map_add' f g := by
    apply Lp.ext
    filter_upwards [outerVec_ae (f+g), Lp.coeFn_add f g, outerVec_ae f,
      outerVec_ae g, Lp.coeFn_add (outerVec f) (outerVec g)] with x h₁ h₂ h₃ h₄ h₅
    rw [h₁, h₅, Pi.add_apply, h₃, h₄]
    by_cases h : x ∈ closedBall (0 : E n) (9/4)
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, Set.indicator_of_mem h, h₂]
      rfl
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, Set.indicator_of_notMem h,
        zero_add]
  map_smul' a f := by
    apply Lp.ext
    filter_upwards [outerVec_ae (a • f), Lp.coeFn_smul a f, outerVec_ae f,
      Lp.coeFn_smul a (outerVec f)] with x h₁ h₂ h₃ h₄
    by_cases h : x ∈ closedBall (0 : E n) (9/4) <;> simp [h₁, h₂, h₃, h₄, h]

/-- Multiplication by the indicator of the output ball. -/
def outer (n : ℕ) : Hn n →L[ℝ] Hn n :=
  (outerLinear n).mkContinuous 1 fun z => by rw [one_mul]; exact outerVec_le z

theorem outer_ae (z : Hn n) :
    (outer n z : E n → ℝ) =ᵐ[volume] (closedBall (0 : E n) (9/4)).indicator (z : E n → ℝ) :=
  outerVec_ae z

theorem outer_norm_le (n : ℕ) : ‖outer n‖ ≤ 1 :=
  (outer n).opNorm_le_bound zero_le_one fun z => by rw [one_mul]; exact outerVec_le z

end Gap.W
