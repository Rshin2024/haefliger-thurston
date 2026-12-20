import AnyProgram

/-!
# Recovering an arbitrarily prescribed uniform order from one height

Take t^(2(n+1)) = σ. The endpoint jet is taken at order at least
2(n+1)(p+1+B), so the scaled high term has the same σ^(p+1) bound
as the low term. The extra half power absorbs the fixed constants.
-/

noncomputable section
namespace HaefligerThurston.Dimension

variable {dim : ℕ}

open HaefligerThurston.Summation HaefligerThurston.Hopf.Rewrite
open HaefligerThurston.Rapid HaefligerThurston.Tame HaefligerThurston.RowRate
open HaefligerThurston.Post MeasureTheory Metric Filter
open HaefligerThurston

variable {μ : Measure (HaefligerThurston.DimSpace dim)} {m : ℕ} {g : (HaefligerThurston.DimGroup dim)} {n i k p B : ℕ} {C s t : ℝ}


lemma scalar_absorb (hs : 0 < s) (ht : 0 < t) (e : t^(2*(n+1)) = s)
    (hC : 0 < C) (he : s ≤ (C^2)⁻¹) : C*s ≤ t^(n+1) := by
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,← pow_mul,Nat.mul_comm (n+1) 2,e,pow_two s,← mul_assoc]
  apply mul_le_of_le_one_left hs.le
  apply (mul_le_mul_of_nonneg_left he (sq_nonneg C)).trans
  rw [mul_inv_cancel₀ (by positivity)]

lemma scaled_height (hs : 0 < s) (hu : s ≤ 1) (ht : 0 < t)
    (e : t^(2*(n+1)) = s) (hk : 2*(n+1)*(p+1+B) ≤ k) :
    (s⁻¹)^B * t^k ≤ s^(p+1) := by
  have le : t ≤ 1 := le_of_pow_le_pow_left₀ (n:=2*(n+1)) (by omega) zero_le_one
    (by rw [one_pow,e]; exact hu)
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ht.le le hk) (by positivity :
    0 ≤ (s⁻¹)^B)).trans
  rw [pow_mul,e,pow_add s (p+1),mul_left_comm,← mul_pow,
    inv_mul_cancel₀ hs.ne',one_pow,mul_one]

lemma interpolate_at (h : Rapid.gauge g (coreDim dim) ≤ C * s^(p+1))
    {K : ℝ} (hK : 1 ≤ K) (high : Rapid.gauge g k ≤ K * s⁻¹^B)
    (hc : 1 ≤ C) (hs : 0 < s) (hu : s ≤ 1)
    (hk : 2*(n+1)*(p+1+B) ≤ k)
    (small : s ≤ (((2*8^k)^n * (C+K))^2)⁻¹) :
    Rapid.gauge g n ≤ s^p := by
  let t := s^(((2*(n+1):ℕ):ℝ)⁻¹)
  have ht : 0 < t := Real.rpow_pos_of_pos hs _
  have e : t^(2*(n+1)) = s := Real.rpow_inv_natCast_pow hs.le (by omega)
  have le : t ≤ 1 := le_of_pow_le_pow_left₀ (n:=2*(n+1)) (by omega) zero_le_one
    (by rw [one_pow,e]; exact hu)
  have b : BoundedJets (move g) := Rapid.bounded g
  have hg : jet (move g) k ≤ K*s⁻¹^B := (gauge_size g k).jet_le.trans high
  have hl : jet (move g) 0 ≤ C*s^(p+1) :=
    (gauge_size g 0).jet_le.trans ((Rapid.gauge_mono g (Nat.zero_le _)).trans h)
  have h₀ : 0 < C := by linarith
  have h₁ : 0 < K := by linarith
  have scaled := scaled_height hs hu ht e hk
  have hsum : jet (move g) 0 + jet (move g) k*t^k ≤ (C+K)*s^(p+1) := by
    rw [add_mul]
    exact add_le_add hl ((mul_le_mul_of_nonneg_right hg (by positivity)).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left scaled h₁.le))
  have ct := scalar_absorb hs ht e (show 0 < (2*8^k)^n * (C+K) by positivity) small
  have nk : n ≤ k := by
    have := Nat.le_mul_of_pos_right (2*(n+1)) (by omega : 0 < p+1+B)
    omega
  apply gauge_le
  intro x i hi
  apply (b.le i x).trans
  apply le_of_mul_le_mul_right _ (pow_pos ht i)
  apply (Rapid.interpolate b (smooth_move g) (hi.trans nk) ht).trans
  have hc' : 1 ≤ (2:ℝ)*8^k :=
    one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by norm_num))
  apply (mul_le_mul (pow_le_pow_right₀ hc' hi) hsum
    (add_nonneg (b.nn _) (mul_nonneg (b.nn _) (by positivity))) (by positivity)).trans
  rw [← mul_assoc,pow_succ s,mul_comm (s^p),← mul_assoc,mul_comm _ (s^p)]
  exact mul_le_mul_of_nonneg_left
    (ct.trans (pow_le_pow_of_le_one ht.le le (by omega))) (by positivity)

variable [μ.IsAddHaarMeasure]

/-- The order and the positive smallness threshold are independent of
the slot, seed, and group element. -/
theorem bridge (μ : Measure (HaefligerThurston.DimSpace dim)) [μ.IsAddHaarMeasure] (n p B floor : ℕ) (hc : 1 ≤ C) :
    ∃ R : ℕ, floor ≤ R ∧ (coreDim dim) ≤ R ∧ ∃ d : ℝ, 0 < d ∧
      ∀ s : ℝ, 0 < s → s ≤ 1 → s ≤ d → ∀ g : (HaefligerThurston.DimGroup dim), Inside g.val 2 →
      Rapid.gauge g (coreDim dim) ≤ C*s^(p+1) → sob μ R g ≤ s⁻¹^B → Rapid.gauge g n ≤ s^p := by
  let k := floor + (coreDim dim) + 2*(n+1)*(p+1+B)
  have d : Module.finrank ℝ (HaefligerThurston.DimSpace dim) + 2 ≤ 2*(dim+4) := by
    rw [finrank_euclideanSpace,Fintype.card_fin]
    omega
  obtain ⟨K,hK,hg⟩ := Tame.gauge_of_sob μ d k
  have hC : 0 < C := by linarith
  have hK' : 0 < K := by linarith
  refine ⟨dim+4+k,by unfold k; omega,by unfold k;omega,(((2*8^k)^n*(C+K))^2)⁻¹,by positivity,?_⟩
  intro s hs hu hsm g h₁ lo hi
  have e := (hg g h₁).trans (mul_le_mul_of_nonneg_left hi hK'.le)
  exact interpolate_at lo hK e hc hs hu (by unfold k;omega) hsm

end HaefligerThurston.Dimension
