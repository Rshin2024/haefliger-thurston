import EvaluationPostGain
/-!
# Normalized averages and the one-derivative high-pass estimate
-/
noncomputable section
namespace HaefligerThurston.Post
open MeasureTheory Set Metric Factor.Kernel Rapid
open scoped ContDiff

variable {X E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {f : X → E} {R : ℝ}
def Within (f : X → E) (r : ℝ) := ∀ x, r < ‖x‖ → f x = 0

omit [NormedSpace ℝ X] [NormedSpace ℝ E] in
lemma Within.compact [ProperSpace X] (h : Within f R) : HasCompactSupport f := by
  apply HasCompactSupport.intro (isCompact_closedBall 0 R)
  intro x hx;apply h
  simpa [mem_closedBall] using hx

variable [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]

structure Device (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] where
  ρ : X → ℝ
  smooth : ContDiff ℝ ∞ ρ
  positive : ∀ x, 0 ≤ ρ x
  support : Within ρ 1
  total : (∫ v, ρ v ∂Measure.addHaar) = 1

def device (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] : Device X := by
  let h := Factor.mollifier (Measure.addHaar : Measure X)
  exact ⟨h.choose,h.choose_spec.1,h.choose_spec.2.1,
    fun x hx => h.choose_spec.2.2.1 x (by rw [mem_closedBall,dist_zero_right];linarith),
    h.choose_spec.2.2.2⟩

namespace Device
variable (P : Device X) {N B : ℝ} {m : ℕ}

def avg (N : ℝ) (f : X → E) := blur Measure.addHaar N P.ρ f

lemma compact : HasCompactSupport P.ρ := P.support.compact

lemma avg_smooth (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (N : ℝ) :
    ContDiff ℝ ∞ (P.avg N f) :=
  blur_smooth _ P.smooth.continuous P.compact hf hc N

lemma avg_fd (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (N : ℝ) :
    fderiv ℝ (P.avg N f) = P.avg N (fderiv ℝ f) :=
  fd_blur _ P.smooth.continuous P.compact hf hc N

lemma avg_inside (hr : Within f R) (hn : 0 < N) :
    Within (P.avg N f) (R + N⁻¹) := by
  intro x hx
  have he (v : X) : P.ρ v • f (x+N⁻¹ • v) = 0 := by
    by_cases h : 1 < ‖v‖
    · rw [P.support v h,zero_smul]
    have hu : ‖N⁻¹ • v‖ ≤ N⁻¹ := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn)]
      exact mul_le_of_le_one_right (inv_pos.mpr hn).le (le_of_not_gt h)
    have hv := norm_sub_le (x+N⁻¹ • v) (N⁻¹ • v)
    rw [add_sub_cancel_right] at hv
    rw [hr _ (by linarith),smul_zero]
  simp [avg,blur,he]

lemma avg_contract (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (h : Size f m B)
    (hn : 1 ≤ N) : Size (P.avg N f) m B := by
  have e : price Measure.addHaar P.ρ 0 = 1 := by
    simp only [price,Nat.zero_add,Finset.range_one,Finset.sum_singleton,mass,norm_iteratedFDeriv_zero,
      Real.norm_eq_abs,abs_of_nonneg (P.positive _),P.total]
  have he := gain Measure.addHaar P.smooth P.compact hf hc hn h 0
  rw [e,pow_zero,one_mul,one_mul] at he
  exact he

variable [CompleteSpace E]
lemma gap_value (hf : ContDiff ℝ ∞ f) (h : ∀ x, ‖fderiv ℝ f x‖ ≤ B) (hn : 0 < N) (x : X) :
    ‖f x - P.avg N f x‖ ≤ N⁻¹ * B := by
  let μ : Measure X := Measure.addHaar
  have hB := (norm_nonneg _).trans (h x)
  have hi := P.smooth.continuous.integrable_of_hasCompactSupport (μ:=μ) P.compact
  have hj := int_shift μ P.smooth.continuous P.compact hf.continuous N x
  have he : f x - P.avg N f x =
      ∫ v, P.ρ v • f x - P.ρ v • f (x+N⁻¹ • v) ∂μ := by
    rw [integral_sub (hi.smul_const _) hj,integral_smul_const]
    change _ = (∫ v, P.ρ v ∂Measure.addHaar) • f x - _
    rw [P.total,one_smul];rfl
  have hb (v : X) :
      ‖P.ρ v • f x - P.ρ v • f (x+N⁻¹ • v)‖ ≤ P.ρ v * (N⁻¹*B) := by
    by_cases e : 1 < ‖v‖
    · simp [P.support _ e]
    rw [←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg (P.positive _)]
    apply mul_le_mul_of_nonneg_left _ (P.positive _)
    have h₁ := convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun y _ => hf.differentiable (by simp) y) (fun y _ => h y)
      (mem_univ (x+N⁻¹ • v)) (mem_univ x)
    rw [←norm_neg (x-(x+N⁻¹ • v)),neg_sub,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hn)] at h₁
    rw [mul_comm N⁻¹ B]
    exact h₁.trans (mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right (inv_pos.mpr hn).le (le_of_not_gt e)) hB)
  rw [he]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun _ => norm_nonneg _) (hi.mul_const (N⁻¹*B))
      (Filter.Eventually.of_forall hb)).trans ?_)
  rw [integral_mul_const]
  change (∫ v, P.ρ v ∂Measure.addHaar) * _ ≤ _
  rw [P.total,one_mul]

lemma gap (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (h : Size f (m+1) B)
    (hn : 0 < N) : Size (f-P.avg N f) m (N⁻¹*B) := by
  induction m generalizing E with
  | zero =>
    intro x i hi
    rw [show i=0 by omega,norm_iteratedFDeriv_zero]
    exact P.gap_value hf (fun x => (size_next h x).value) hn x
  | succ m ih =>
    apply size_succ (f:=f-P.avg N f) (fun x => P.gap_value hf (fun y => (size_next h y).value) hn x)
    have e : fderiv ℝ (f-P.avg N f) = fderiv ℝ f - P.avg N (fderiv ℝ f) := by
      funext x
      rw [fderiv_sub (hf.differentiable (by simp) x)
        ((P.avg_smooth hf hc N).differentiable (by simp) x),P.avg_fd hf hc]
      rfl
    rw [e]
    exact ih (hf.fderiv_right (m:=∞) (by simp)) (hc.fderiv ℝ) (size_next h)

end Device
end HaefligerThurston.Post
