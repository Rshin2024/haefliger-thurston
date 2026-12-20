import MotionInverse

/-! A bounded global time cutoff with arbitrarily slow derivative
after rescaling. -/
noncomputable section
namespace HaefligerThurston.Motion
open Rapid Filter Real Set Metric ThinArray ThinArray.Internal
open scoped ContDiff RealInnerProductSpace
variable {I E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : I → E → F} {u : I → E → E} {a : Weight I} {n : ℕ} {b c : ℝ}

lemma transition (n : ℕ) :
    ∃ c, 0≤c ∧ Size smoothTransition n c := by
  obtain ⟨C,u⟩ := (Collar.transition_global n).cost
  let t : Collar.Param := ⟨1,one_pos,le_rfl⟩
  exact ⟨C.val t,C.nn t,fun x => u t x (Set.mem_univ _)⟩

lemma gradient : ∃ c : ℝ, 0≤c ∧ ∀ t, ‖fderiv ℝ smoothTransition t‖ ≤ c := by
  obtain ⟨c,e,v⟩ := transition 1
  exact ⟨c,e,fun t => by rw [←norm_iteratedFDeriv_one];exact v t 1 le_rfl⟩

def scaled (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (b : ℝ) :=
  b⁻¹ • (ContinuousLinearMap.fst ℝ ℝ E)

def clock (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (b : ℝ) :=
  smoothTransition ∘ scaled E b

lemma scaled_estimate (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (h : 1≤b) :
    ‖scaled E b‖ ≤ b⁻¹ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  rw [scaled,smul_apply,norm_smul,Real.norm_of_nonneg (by positivity : 0≤b⁻¹)]
  exact mul_le_mul_of_nonneg_left (norm_fst_le x) (by positivity)

lemma clock_smooth (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (b : ℝ) :
    ContDiff ℝ ∞ (clock E b) :=
  smoothTransition.contDiff.comp (scaled E b).contDiff

lemma clock_bounded (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (h : 1≤b) (n : ℕ) :
    ∃ c, 0≤c ∧ Size (clock E b) n c := by
  obtain ⟨c,e,w⟩ := transition n
  exact ⟨c,e,Fourier.Gauge.pre ((scaled_estimate E h).trans (inv_le_one_of_one_le₀ h))
    smoothTransition.contDiff w⟩

lemma clock_small (h : 1≤b) (g : ∀ t, ‖fderiv ℝ smoothTransition t‖ ≤ c) (x : ℝ × E) :
    ‖fderiv ℝ (clock E b) x‖ ≤ c * b⁻¹ := by
  rw [clock,fderiv_comp _ ((show ContDiff ℝ ∞ smoothTransition from smoothTransition.contDiff).differentiable (by simp) _)
    (scaled E b).differentiableAt,ContinuousLinearMap.fderiv]
  exact (ContinuousLinearMap.opNorm_comp_le ..).trans
    (mul_le_mul (g _) (scaled_estimate E h) (norm_nonneg _) ((norm_nonneg _).trans (g 0)))

end HaefligerThurston.Motion
