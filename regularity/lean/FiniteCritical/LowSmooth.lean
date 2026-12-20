import FiniteCritical.RapidCompact
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Tactic.Positivity
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! Uniform top and lower derivative estimates for compactly supported smoothing. -/
noncomputable section
namespace Critical.Low
open FiniteOrderTools.Rapid MeasureTheory Metric
open scoped ContDiff Convolution Pointwise

variable {E F U V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {n : ℕ} {a b : ℝ} {f : E → F}

lemma grow (h : Size f n a) {m : ℕ} (hm : m ≤ n) (hab : a ≤ b) :
    Size f m b := fun x => (h x).mono hm hab

lemma lower (h : Size f (n+1) a) : Size (fderiv ℝ f) n a := fun x => (h x).next

lemma raise (h : ∀ x, ‖f x‖ ≤ a) (d : Size (fderiv ℝ f) n a) :
    Size f (n+1) a := by
  intro x i hi
  cases i with
  | zero => rw [norm_iteratedFDeriv_zero]; exact h _
  | succ i =>
    rw [← norm_iteratedFDeriv_fderiv]
    exact d x i (Nat.le_of_succ_le_succ hi)

section Smoothing
variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

omit [FiniteDimensional ℝ E] in
lemma convolve_value (L : U →L[ℝ] F →L[ℝ] V)
    {K : E → U} (hK : ContDiff ℝ ∞ K) (hc : HasCompactSupport K)
    (hf : Continuous f) (ha : ∀ x, ‖f x‖ ≤ a) (x : E) :
    ‖(K ⋆[L, μ] f) x‖ ≤ (‖L‖ * ∫ z, ‖K z‖ ∂μ) * a := by
  have hi : Integrable K μ := hK.continuous.integrable_of_hasCompactSupport hc
  have hh := (hc.convolutionExists_left_of_continuous_right L hi.locallyIntegrable hf x).integrable
  rw [convolution_def]
  apply (norm_integral_le_integral_norm _).trans
  refine (integral_mono hh.norm ((hi.norm.const_mul ‖L‖).mul_const a) ?_).trans_eq ?_
  · intro t
    exact ((L (K t)).le_opNorm _).trans
      (mul_le_mul (L.le_opNorm _) (ha _) (norm_nonneg _) (by positivity))
  · rw [integral_mul_const,integral_const_mul]

/-- Uniform bounds for all output derivatives, using only the supremum of the input. -/
lemma convolve_high (L : U →L[ℝ] F →L[ℝ] V) {K : E → U}
    (hK : ContDiff ℝ ∞ K) (hc : HasCompactSupport K) (k : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (f : E → F) (a : ℝ), Continuous f → (∀ x, ‖f x‖ ≤ a) →
      Size (K ⋆[L, μ] f) k (C * a) := by
  induction k generalizing U V with
  | zero =>
    refine ⟨max 1 (‖L‖ * ∫ z, ‖K z‖ ∂μ),le_max_left _ _,?_⟩
    intro f a hf ha x i hi
    rw [show i=0 by omega,norm_iteratedFDeriv_zero]
    exact (convolve_value μ L hK hc hf ha x).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) ((norm_nonneg _).trans (ha 0)))
  | succ k ih =>
    obtain ⟨C,hC,t⟩ := ih (L.precompL E) (hK.fderiv_right (m:=∞) (by simp)) (hc.fderiv ℝ)
    refine ⟨max C (‖L‖ * ∫ z, ‖K z‖ ∂μ),hC.trans (le_max_left _ _),?_⟩
    intro f a hf ha
    have h₀ := (norm_nonneg _).trans (ha 0)
    apply raise
    · exact fun x => (convolve_value μ L hK hc hf ha x).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) h₀)
    · let : ProperSpace E := FiniteDimensional.proper_rclike ℝ E
      have : Measure.Regular μ := by infer_instance
      have hd : fderiv ℝ (K ⋆[L, μ] f) = fderiv ℝ K ⋆[L.precompL E,μ] f :=
        funext fun x => (hc.hasFDerivAt_convolution_left L (hK.of_le (by simp))
          hf.locallyIntegrable x).fderiv
      rw [hd]
      exact grow (t f a hf ha) le_rfl (mul_le_mul_of_nonneg_right (le_max_left _ _) h₀)

variable [HasContDiffBump E] (φ : ContDiffBump (0:E))

def smear (g : E → F) : E → F :=
  φ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] g

lemma smear_smooth (hf : Continuous f) : ContDiff ℝ ∞ (smear μ φ f) := by
  let : ProperSpace E := FiniteDimensional.proper_rclike ℝ E
  exact (φ.hasCompactSupport_normed (μ:=μ)).contDiff_convolution_left _ φ.contDiff_normed
    hf.locallyIntegrable

lemma smear_high (k : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (f : E → F) (a : ℝ), Continuous f → (∀ x, ‖f x‖ ≤ a) →
      Size (smear μ φ f) k (C * a) :=
  convolve_high μ (ContinuousLinearMap.lsmul ℝ ℝ)
    φ.contDiff_normed φ.hasCompactSupport_normed k

lemma smear_d (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) :
    fderiv ℝ (smear μ φ f) = smear μ φ (fderiv ℝ f) := by
  funext x
  exact (hc.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ)
    φ.continuous_normed.locallyIntegrable hf x).fderiv

variable [CompleteSpace F]

lemma smear_dist (hf : Continuous f) (x : E) (z : F) (ha : 0 ≤ a)
    (d : ∀ y ∈ ball x φ.rOut, dist (f y) z ≤ a) :
    dist (smear μ φ f x) z ≤ a :=
  dist_convolution_le ha (φ.support_normed_eq (μ:=μ)).subset φ.nonneg_normed
    φ.integral_normed hf.aestronglyMeasurable d

lemma smear_value (hf : Continuous f) (h : ∀ x, ‖f x‖ ≤ a) (x : E) :
    ‖smear μ φ f x‖ ≤ a := by
  rw [← dist_zero_right]
  exact smear_dist μ φ hf x _ ((norm_nonneg _).trans (h 0))
    (fun y _ => by rw [dist_zero_right]; exact h y)

lemma smear_size (hf : ContDiff ℝ n f) (hc : HasCompactSupport f) (h : Size f n a) :
    Size (smear μ φ f) n a := by
  induction n generalizing F with
  | zero =>
    intro x i hi
    rw [show i=0 by omega,norm_iteratedFDeriv_zero]
    exact smear_value μ φ hf.continuous (fun y => (h y).value) x
  | succ n ih =>
    apply raise (smear_value μ φ hf.continuous (fun y => (h y).value))
    have h1 : ContDiff ℝ 1 f := hf.of_le (by simp)
    rw [smear_d μ φ h1 hc]
    exact ih (hf.fderiv_right (by simp)) (hc.fderiv _) (lower h)

lemma smear_close (hf : ContDiff ℝ 1 f) (h : Size f (n+1) a) (x : E) :
    ‖(f - smear μ φ f) x‖ ≤ a*φ.rOut := by
  have ha := (h 0).nonneg
  rw [Pi.sub_apply,← dist_eq_norm,dist_comm]
  apply smear_dist μ φ hf.continuous x (f x) (mul_nonneg ha φ.rOut_pos.le)
  intro y hy
  rw [dist_eq_norm]
  refine ((convex_univ : Convex ℝ (Set.univ : Set E)).norm_image_sub_le_of_norm_fderiv_le
    (fun y _ => hf.differentiable one_ne_zero y)
    (fun y _ => (lower h y).value) (Set.mem_univ x) (Set.mem_univ y)).trans ?_
  exact mul_le_mul_of_nonneg_left (by rw [← dist_eq_norm]; exact (mem_ball.mp hy).le) ha

lemma smear_error (hf : ContDiff ℝ (n+1 : ℕ) f) (hc : HasCompactSupport f)
    (h : Size f (n+1) a) : Size (f - smear μ φ f) n (a*φ.rOut) := by
  induction n generalizing F with
  | zero =>
    intro x i hi
    rw [show i=0 by omega,norm_iteratedFDeriv_zero]
    exact smear_close μ φ (hf.of_le (by simp)) h x
  | succ n ih =>
    have h1 : ContDiff ℝ 1 f := hf.of_le (by simp)
    apply raise (smear_close μ φ h1 h)
    have ed : fderiv ℝ (f - smear μ φ f) = fderiv ℝ f - fderiv ℝ (smear μ φ f) := by
      funext x
      exact fderiv_sub (h1.differentiable one_ne_zero x)
        ((smear_smooth μ φ hf.continuous).differentiable (by simp) x)
    rw [ed,smear_d μ φ h1 hc]
    exact ih (hf.fderiv_right (by simp)) (hc.fderiv _) (lower h)

omit [CompleteSpace F] in
lemma smear_support (rf : ∀ x, b < ‖x‖ → f x = 0) :
    ∀ x, b+φ.rOut < ‖x‖ → smear μ φ f x = 0 := by
  intro x hx
  by_contra e
  have ht := (support_convolution_subset (ContinuousLinearMap.lsmul ℝ ℝ)
    (μ:=μ) (f:=φ.normed μ) (g:=f)) e
  obtain ⟨u,hu,v,hv,rfl⟩ := ht
  have hu' : ‖u‖ < φ.rOut := by
    rw [φ.support_normed_eq] at hu
    simpa [mem_ball] using hu
  have hv' : ‖v‖ ≤ b := le_of_not_gt fun h => hv (rf v h)
  linarith [norm_add_le u v]

end Smoothing
end Critical.Low
