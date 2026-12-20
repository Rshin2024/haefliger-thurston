import FiniteDirect.RapidJets

/-! Scaled Landau interpolation, using only the one-step Taylor
bound and bounded derivatives on the whole space. -/
noncomputable section
namespace FiniteOrderTools.Rapid
open Filter Metric
open scoped ContDiff
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F}

lemma interpolate_step {K t a b c q : ℝ} (hk : 1 ≤ K) (hq : 0 ≤ q)
    (ht : 0 < t)
    (first : b * (t / (2*K)) ≤ 2*a + c*(t / (2*K))^2)
    (second : c * t ≤ K * (b + q)) :
    b * t ≤ K * 8 * (a + q*t) := by
  have hp : 0 < K := by linarith
  have h : b * t * (2*K) ≤ 2*a * (2*K)^2 + c*t^2 := by
    field_simp at first
    linarith
  have e := mul_le_mul_of_nonneg_right second ht.le
  have a' : b*t ≤ 8*K*a + q*t := by
    apply le_of_mul_le_mul_left _ hp
    linarith
  nlinarith [mul_le_mul_of_nonneg_right hk (mul_nonneg hq ht.le),mul_nonneg hq ht.le]

theorem interpolate_first (B : BoundedJets f) (h : ContDiff ℝ ∞ f)
    (n : ℕ) {t : ℝ} (ht : 0 < t) :
    jet f 1 * t ≤ 8^n * (jet f 0 + jet f (n+1)*t^(n+1)) := by
  induction n generalizing F with
  | zero => simpa using (le_add_of_nonneg_left (B.nn 0) : jet f 1 * t ≤ _ + _)
  | succ n ih =>
    have u := ih B.next (h.fderiv_right (m:=∞) (by simp))
    rw [jet_next,jet_next,jet_next] at u
    rw [pow_succ (8:ℝ) n,pow_succ t (n+1),←mul_assoc (jet f _) (t^(n+1))]
    apply interpolate_step (one_le_pow₀ (by norm_num))
      (mul_nonneg (B.nn _) (by positivity)) ht _ u
    exact adjacent B h (by positivity)

theorem interpolate (B : BoundedJets f) (h : ContDiff ℝ ∞ f)
    {i n : ℕ} (hi : i ≤ n) {t : ℝ} (ht : 0 < t) :
    jet f i * t^i ≤ (2*8^n)^i * (jet f 0 + jet f n*t^n) := by
  induction i generalizing F n with
  | zero =>
    simpa using le_add_of_nonneg_right (a:=jet f 0) (mul_nonneg (B.nn n) (pow_nonneg ht.le n))
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      have he := ih B.next (h.fderiv_right (m:=∞) (by simp)) (Nat.le_of_succ_le_succ hi)
      rw [jet_next,jet_next,jet_next] at he
      have hn := B.nn 0
      let v := jet f (n+1)*t^(n+1)
      have hv : 0 ≤ v := mul_nonneg (B.nn _) (by positivity)
      have hk : 1 ≤ (8:ℝ)^n := one_le_pow₀ (by norm_num)
      have lb : (jet f 1 + jet f (n+1)*t^n)*t ≤ 2*8^(n+1)*(jet f 0+v) := by
        rw [add_mul,mul_assoc (jet f _), ←pow_succ]
        have p : jet f 1*t ≤ 8^n*(jet f 0+v) := interpolate_first B h n ht
        change jet f 1 * t + v ≤ _
        rw [pow_succ (8:ℝ) n]
        nlinarith [mul_le_mul_of_nonneg_right hk hv,mul_nonneg (show (0:ℝ) ≤ 8^n by positivity) hn]
      calc
        _ = jet f (i+1) * t^i * t := by rw [pow_succ,mul_assoc]
        _ ≤ (2*8^n)^i * (jet f 1 + jet f (n+1)*t^n) * t :=
          mul_le_mul_of_nonneg_right he ht.le
        _ ≤ (2*8^(n+1))^i * (2*8^(n+1)*(jet f 0+v)) := by
          rw [mul_assoc]
          exact mul_le_mul (by gcongr <;> norm_num) lb
            (mul_nonneg (add_nonneg (B.nn _) (mul_nonneg (B.nn _) (by positivity))) ht.le)
            (by positivity)
        _ = _ := by unfold v;ring

end FiniteOrderTools.Rapid
