import EvaluationPost
/-!
# Transfer of any fixed derivative loss to the kernel

The price of j transferred derivatives is N^j where 1/N is the radius.
The exponent is independent of the order remaining on the input.
-/
noncomputable section
namespace HaefligerThurston.Post
open MeasureTheory Set Metric Factor.Kernel Rapid
open scoped ContDiff
variable {X E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  (μ : Measure X) [μ.IsAddHaarMeasure]
  {f : X → E} {ρ : X → ℝ} {N B : ℝ} {j r : ℕ}

def mass (ρ : X → ℝ) (j : ℕ) := ∫ x, ‖iteratedFDeriv ℝ j ρ x‖ ∂μ

omit [FiniteDimensional ℝ X] [BorelSpace X] [μ.IsAddHaarMeasure] in
lemma mass_nn (ρ : X → ℝ) (j : ℕ) : 0 ≤ mass μ ρ j :=
  integral_nonneg (fun _ => norm_nonneg _)

omit [FiniteDimensional ℝ X] in
lemma mass_dir (hρ : ContDiff ℝ ∞ ρ) (hk : HasCompactSupport ρ)
    {v : X} (hv : ‖v‖ = 1) (j : ℕ) : mass μ (dir v ρ) j ≤ mass μ ρ (j+1) := by
  apply integral_mono_of_nonneg (Filter.Eventually.of_forall (fun _ => norm_nonneg _))
    (((hρ.continuous_iteratedFDeriv (m:=j+1) (by simp)).integrable_of_hasCompactSupport
      (hk.iteratedFDeriv _)).norm)
  apply Filter.Eventually.of_forall
  intro x
  have h := norm_iteratedFDeriv_clm_apply_const (c:=v) (x:=x)
    ((hρ.fderiv_right (m:=∞) (by simp)).contDiffAt) (show (j:WithTop ℕ∞) ≤ ∞ by simp)
  rw [hv,one_mul,norm_iteratedFDeriv_fderiv] at h
  exact h

lemma gain_zero (hρ : ContDiff ℝ ∞ ρ) (hk : HasCompactSupport ρ)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (hn : 0 < N)
    (hb : ∀ x, ‖f x‖ ≤ B) (x : X) (j : ℕ) :
    ‖iteratedFDeriv ℝ j (blur μ N ρ f) x‖ ≤ mass μ ρ j * N^j * B := by
  have hB := (norm_nonneg _).trans (hb 0)
  induction j generalizing ρ with
  | zero =>
    simp only [mass, norm_iteratedFDeriv_zero, pow_zero,mul_one]
    exact blur_norm μ hρ.continuous hk hb _ _
  | succ j ih =>
    have hm := mass_nn μ ρ (j+1)
    rw [←norm_iteratedFDeriv_fderiv]
    apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
    intro t
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
    intro v hv
    have e := ((ContinuousLinearMap.apply ℝ E) v).iteratedFDeriv_comp_left
      (((blur_smooth μ hρ.continuous hk hf hc N).fderiv_right (m:=∞) (by simp)).contDiffAt)
      (show (j:WithTop ℕ∞) ≤ ∞ by simp) (x:=x)
    have hu : ⇑((ContinuousLinearMap.apply ℝ E) v) ∘ fderiv ℝ (blur μ N ρ f) =
        (-N) • blur μ N (dir v ρ) f := by
      change dir v _ = _
      rw [dir_blur μ N hρ.continuous hk hf hc]
      exact funext fun y => blur_dir μ hn hρ hk hf v y
    rw [hu] at e
    have h₁ := dir_cont hρ v
    have h₂ := dir_support hk v
    have hh := (iteratedFDeriv ℝ j ((-N) • blur μ N (dir v ρ) f) x).le_opNorm t
    rw [e] at hh
    apply hh.trans
    rw [←e,iteratedFDeriv_const_smul_apply (i:=j)
      ((blur_smooth μ h₁.continuous h₂ hf hc N).of_le (by simp)).contDiffAt,
      norm_smul,Real.norm_eq_abs, abs_neg,abs_of_pos hn]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply (mul_le_mul_of_nonneg_left (ih h₁ h₂) hn.le).trans
    have h3 := mul_le_mul_of_nonneg_right (mass_dir μ hρ hk hv j)
      (show 0 ≤ N^(j+1)*B by positivity)
    exact le_trans (by ring_nf; exact le_rfl) (h3.trans_eq (by ring))

def price (ρ : X → ℝ) (j : ℕ) := ∑ i ∈ Finset.range (j+1), mass μ ρ i

omit [FiniteDimensional ℝ X] [BorelSpace X] [μ.IsAddHaarMeasure] in
lemma price_nn (ρ : X → ℝ) (j : ℕ) : 0 ≤ price μ ρ j :=
  Finset.sum_nonneg fun _ _ => mass_nn _ _ _

omit [FiniteDimensional ℝ X] [BorelSpace X] [μ.IsAddHaarMeasure] in
lemma mass_price (ρ : X → ℝ) {k j : ℕ} (hk : k ≤ j) : mass μ ρ k ≤ price μ ρ j :=
  Finset.single_le_sum (f:=mass μ ρ) (fun _ _ => mass_nn _ _ _)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))

theorem gain (hρ : ContDiff ℝ ∞ ρ) (hk : HasCompactSupport ρ)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (hn : 1 ≤ N)
    (h : Size f r B) (j : ℕ) :
    Size (blur μ N ρ f) (r+j) (price μ ρ j * N^j * B) := by
  have hN := zero_lt_one.trans_le hn
  have hB := (h 0).nonneg
  induction r generalizing E with
  | zero =>
    rw [Nat.zero_add]
    intro x k hk'
    apply (gain_zero μ hρ hk hf hc hN (fun x => (h x).value) x k).trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul (mass_price μ ρ hk')
      (pow_le_pow_right₀ hn hk') (by positivity) (price_nn μ ρ j)) hB
  | succ r ih =>
    rw [Nat.succ_add]
    apply size_succ
    · intro x
      have b := gain_zero μ hρ hk hf hc hN (fun x => (h x).value) x 0
      rw [norm_iteratedFDeriv_zero] at b
      exact b.trans (mul_le_mul_of_nonneg_right (mul_le_mul (mass_price μ ρ (Nat.zero_le j))
        (pow_le_pow_right₀ hn (Nat.zero_le j)) (by positivity) (price_nn μ ρ j)) hB)
    · rw [fd_blur μ hρ.continuous hk hf hc]
      exact ih (hf.fderiv_right (m:=∞) (by simp)) (hc.fderiv ℝ) (size_next h)

end HaefligerThurston.Post
