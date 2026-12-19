import FactorChain

/-!
# Integral estimate on the actual chain-rule remainder

The inputs are individual interpolation majorants and a first derivative
bound. No bound on a product of derivatives or on a nonlinear composition
is assumed. The measure can be normalized on the common compact support.
-/

noncomputable section
namespace HaefligerThurston.Factor.Partitions
open MeasureTheory Set
open scoped ENNReal ContDiff

variable {r : ℕ} {X Y Z : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {g : Y → Z} {f : X → Y} {v : Fin r → X}

lemma term_continuous (hg : ContDiff ℝ ∞ g) (hf : ContDiff ℝ ∞ f)
    (v : Fin r → X) (c : OrderedFinpartition r) :
    Continuous (fun x => term g f x v c) := by
  have hg' := hg.continuous_iteratedFDeriv (m := c.length) (by simp)
  apply (hg'.comp hf.continuous).eval
  apply continuous_pi
  intro i
  exact (hf.continuous_iteratedFDeriv (m := c.partSize i) (by simp)).eval_const _

lemma factor_nn (x : X) (c : OrderedFinpartition r) (i : Option (Active c)) :
    0 ≤ factor g f x v c i := by
  cases i <;> exact norm_nonneg _

def err (g : Y → Z) (f : X → Y) (v : Fin r → X) (x : X) :=
  iteratedFDeriv ℝ r (g ∘ f) x v -
    (iteratedFDeriv ℝ r g (f x) (fun i => fderiv ℝ f x (v i)) +
      fderiv ℝ g (f x) (iteratedFDeriv ℝ r f x v))

lemma err_sq (hr : 1 < r) (hg : ContDiff ℝ ∞ g) (hf : ContDiff ℝ ∞ f)
    (v : Fin r → X) (x : X) :
    ENNReal.ofReal ‖err g f v x‖^2 ≤
      ENNReal.ofReal ((middle hr).card:ℝ) *
      ∑ c ∈ middle hr, ENNReal.ofReal ‖term g f x v c‖^2 := by
  rw [err,chain hr hg hf,add_sub_cancel_left]
  have h1 := norm_sum_le (middle hr) (term g f x v)
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq (middle hr) (fun _ => (1:ℝ))
    (fun c => ‖term g f x v c‖)
  simp only [one_mul,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one] at h2
  have h := ENNReal.ofReal_le_ofReal ((pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2)
  rw [ENNReal.ofReal_pow (norm_nonneg _), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)] at h
  simp only [ENNReal.ofReal_pow (norm_nonneg _)] at h
  exact h

variable [MeasurableSpace X] {μ : Measure X} {B H : ℝ≥0∞} {M : ℝ}

/-- Each individual interpolation estimate is the hypothesis used by
lower_product. The factor indexed by none is the outer derivative. -/
def Interpolates (μ : Measure X) (g : Y → Z) (f : X → Y) (v : Fin r → X)
    (B H : ℝ≥0∞) (c : OrderedFinpartition r) (C : Option (Active c) → ℝ≥0∞) : Prop :=
  ∃ G : Option (Active c) → X → ℝ≥0∞,
    (∀ i, AEMeasurable (G i) μ) ∧ (∀ i, (∫⁻ x, G i x ∂μ) ≤ H) ∧
    ∀ i x, ENNReal.ofReal ‖factor g f x v c i‖^2 ≤
      C i * B ^ (1-exponent r (order c i)) * G i x ^ exponent r (order c i)

lemma term_sq {hr : 1 < r} (hr' : 3 < r) {c : OrderedFinpartition r} (hc : c ∈ middle hr)
    (hm : μ univ ≤ 1) (hb : B ≤ 1) (hH : B ≤ H) (hM : 1 ≤ M)
    (h1 : ∀ x i, ‖fderiv ℝ f x (v i)‖ ≤ M)
    {C : Option (Active c) → ℝ≥0∞} (hint : Interpolates μ g f v B H c C) :
    (∫⁻ x, ENNReal.ofReal ‖term g f x v c‖^2 ∂μ) ≤
      ENNReal.ofReal ((M^c.length)^2) * ((∏ i, C i) * H) := by
  obtain ⟨G,hg,hG,hi⟩ := hint
  obtain ⟨hl,hu,ht,_⟩ := middle_budget hc
  let u := fun i x => ENNReal.ofReal ‖factor g f x v c i‖
  have h := lower_product hm hr' (order c) hl hu ht.le u G C hb hH hg hG hi
  apply le_trans _ (mul_le_mul_right h _)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro x
  have hh := ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _)
    (term_le g f x v c hM (h1 x)) 2)
  rw [ENNReal.ofReal_pow (norm_nonneg _),mul_pow,ENNReal.ofReal_mul (sq_nonneg _),
    ENNReal.ofReal_pow (Finset.prod_nonneg fun i _ => factor_nn (f := f) (g := g) (v := v) x c i),
    ENNReal.ofReal_prod_of_nonneg (fun i _ => factor_nn (f := f) (g := g) (v := v) x c i)] at hh
  have he (i) : u i x = ENNReal.ofReal (factor g f x v c i) := by
    unfold u
    rw [Real.norm_of_nonneg (factor_nn (f := f) (g := g) (v := v) x c i)]
  dsimp only
  simp only [he]
  exact hh

variable [BorelSpace X]

theorem chain_remainder (hr : 3 < r) (hg : ContDiff ℝ ∞ g) (hf : ContDiff ℝ ∞ f)
    (hm : μ univ ≤ 1) (hb : B ≤ 1) (hH : B ≤ H) (hM : 1 ≤ M)
    (h1 : ∀ x i, ‖fderiv ℝ f x (v i)‖ ≤ M)
    (C : ∀ c : OrderedFinpartition r, Option (Active c) → ℝ≥0∞)
    (hint : ∀ c ∈ middle (show 1 < r by omega), Interpolates μ g f v B H c (C c)) :
    (∫⁻ x, ENNReal.ofReal ‖err g f v x‖^2 ∂μ) ≤
      ENNReal.ofReal ((middle (show 1 < r by omega)).card:ℝ) *
      (∑ c ∈ middle (show 1 < r by omega),
        ENNReal.ofReal ((M^c.length)^2) * (∏ i, C c i)) * H := by
  have h : 1 < r := by omega
  apply le_trans (lintegral_mono (err_sq h hg hf v))
  have hm' (c : OrderedFinpartition r) :
      Measurable (fun x => ENNReal.ofReal ‖term g f x v c‖^2) :=
    ((term_continuous hg hf v c).norm.measurable.ennreal_ofReal).pow_const _
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_finsetSum _ (fun c _ => hm' c),mul_assoc, Finset.sum_mul]
  apply mul_le_mul_right
  apply Finset.sum_le_sum
  intro c hc
  rw [mul_assoc]
  exact term_sq hr hc hm hb hH hM h1 (hint c hc)

end HaefligerThurston.Factor.Partitions
