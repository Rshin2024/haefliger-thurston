import Bootstrap

/-!
# Unbounded derivative orders and subexponential size

No monotonicity of M in the derivative order is needed. Once order r is
available, the high estimate for r+1 acts on an arbitrary finite initial
norm. A fixed additive excess in the logarithm first persists, then is
absorbed by the strict margin in the exponent.
-/

noncomputable section
open Real Filter
open scoped Topology

namespace HaefligerThurston.Bootstrap

lemma contraction {x e : ℕ → ℝ} {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1)
    (hx : ∀ n, 0 ≤ x n) (step : ∀ n, x (n+1) ≤ a*x n + e n)
    (he : Tendsto e atTop (𝓝 0)) : Tendsto x atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun b hb => Eventually.of_forall fun n => hb.trans_le (hx n), ?_⟩
  intro b hb
  have hsmall : 0 < (1-a)*(b/2) := mul_pos (sub_pos.mpr ha') (by linarith)
  obtain ⟨j, hj⟩ := eventually_atTop.mp (he.eventually_le_const hsmall)
  have bound (k : ℕ) : x (j+k) ≤ b/2 + a^k*x j := by
    induction k with
    | zero => simp; linarith
    | succ k ih =>
      refine (step (j+k)).trans ?_
      rw [pow_succ]
      linarith [mul_le_mul_of_nonneg_left ih ha, hj (j+k) (Nat.le_add_right _ _)]
  have hpow : Tendsto (fun k : ℕ => a^k*x j) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one ha ha').mul_const (x j)
  obtain ⟨k,hk⟩ := eventually_atTop.mp ((tendsto_order.mp hpow).2 (b/2) (by linarith))
  refine eventually_atTop.mpr ⟨j+k, fun n hn => ?_⟩
  have h := bound (n-j)
  rw [Nat.add_sub_of_le (by omega : j ≤ n)] at h
  linarith [hk (n-j) (by omega)]

namespace Tower

variable {p : Parameters} (X : Tower p)

/-- The only hypothesis about previous orders concerns r. We never presume
the order r+1 norm is bounded uniformly at its first use. -/
lemma promote (localEst : X.LocalBounds) {r : ℕ} (hr : p.r₀ ≤ r)
    (prior : ∀ᶠ i in atTop, X.Good i r) : ∀ᶠ i in atTop, X.Good i (r+1) := by
  let q := r+1
  let a := p.C+2+(2*p.D+1)
  have hq : p.r₀ ≤ q := hr.trans (Nat.le_succ r)
  have ev : ∀ᶠ i in atTop, X.Good i r ∧ q ≤ X.cap i ∧
      X.c q ≤ exp (X.T i) ∧ (q : ℝ)*p.cost ≤ X.T i := by
    filter_upwards [prior, X.capUnbounded.eventually (eventually_ge_atTop q),
      X.time_unbounded.eventually (eventually_ge_atTop (X.c q)),
      X.time_unbounded.eventually (eventually_ge_atTop ((q : ℝ)*p.cost))]
      with i h₁ h₂ h₃ h₄
    exact ⟨h₁, h₂, h₃.trans (by linarith [add_one_le_exp (X.T i)]), h₄⟩
  obtain ⟨j,hj⟩ := eventually_atTop.mp ev
  let E := X.M j q
  have hE : 0 ≤ E := X.Mnn _ _
  have advance (i : ℕ) (hi : j ≤ i) (h : X.M i q ≤ exp (p.B*X.T i + E)) :
      X.M (i+1) q ≤ exp (a*X.T i + E) := by
    obtain ⟨good, _, hc, cheap⟩ := hj i hi
    exact X.advance_norm localEst (X.all_ready localEst i) hq hc
      (X.power_cost hr (X.order_ge good) (le_refl _) cheap) hE h
  have carried (i : ℕ) (hi : j ≤ i) : X.M i q ≤ exp (p.B*X.T i + E) := by
    induction i, hi using Nat.le_induction with
    | base =>
      have : E ≤ exp E := by linarith [add_one_le_exp E]
      exact this.trans (exp_le_exp.mpr (le_add_of_nonneg_left (mul_pos p.Bpos (X.time_pos j)).le))
    | succ i hi ih =>
      refine (advance i hi ih).trans (exp_le_exp.mpr ?_)
      rw [X.geometric, ← mul_assoc]
      exact add_le_add_left (mul_le_mul_of_nonneg_right p.highMargin.le (X.time_pos i).le) E
  have gap : 0 < p.B*p.κ-a := sub_pos.mpr p.highMargin
  have absorb := (X.time_unbounded.const_mul_atTop gap).eventually (eventually_ge_atTop E)
  obtain ⟨n,hn⟩ := eventually_atTop.mp (absorb.and (eventually_ge_atTop j))
  refine eventually_atTop.mpr ⟨n+1, ?_⟩
  rintro (_ | i) hi
  · omega
  have ⟨enough, start⟩ := hn i (by omega)
  have ⟨_, hcap, hc, _⟩ := hj (i+1) (by omega)
  refine ⟨hcap, hq, ?_, hc⟩
  refine (advance i start (carried i start)).trans (exp_le_exp.mpr ?_)
  rw [X.geometric]
  change E ≤ (p.B*p.κ-a)*X.T i at enough
  linarith

theorem eventually_good (localEst : X.LocalBounds) {r : ℕ} (hr : p.r₀ ≤ r) :
    ∀ᶠ i in atTop, X.Good i r := by
  induction r, hr using Nat.le_induction with
  | base => exact Eventually.of_forall fun i => (X.all_ready localEst i).base
  | succ r hr ih => exact X.promote localEst hr ih

theorem order_unbounded (localEst : X.LocalBounds) : Tendsto X.order atTop atTop := by
  refine tendsto_atTop.mpr fun r => ?_
  filter_upwards [X.eventually_good localEst (le_max_left p.r₀ r)] with i good
  exact (le_max_right p.r₀ r).trans (X.order_ge good)

lemma h_ratio {i r : ℕ} (hr : p.r₀ ≤ r) (hle : r ≤ X.order i) :
    X.h i / X.T i ≤ p.D / ↑(r-p.s) + p.cost / X.T i := by
  rw [div_le_iff₀ (X.time_pos i), add_mul, div_mul_cancel₀ _ (X.time_pos i).ne']
  exact X.h_of_order hr hle

theorem radius_small (localEst : X.LocalBounds) :
    Tendsto (fun i => X.h i / X.T i) atTop (𝓝 0) := by
  have den : Tendsto (fun i => (↑(X.order i-p.s) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp ((tendsto_sub_atTop_nat p.s).comp
      (X.order_unbounded localEst))
  have lim := (den.const_div_atTop p.D).add (X.time_unbounded.const_div_atTop p.cost)
  rw [add_zero] at lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
    (Eventually.of_forall fun i => div_nonneg (X.h_nn i) (X.time_pos i).le) ?_
  exact Eventually.of_forall fun i => X.h_ratio (X.all_ready localEst i).selected.2.1
    (le_refl _)

/-- Includes carried heights if w contains the maximum of earlier
logarithmic frequency heights and d is at least one. -/
theorem width_small (localEst : X.LocalBounds) :
    Tendsto (fun i => X.w i / X.T i) atTop (𝓝 0) := by
  let force := fun i => (p.A/p.κ) * (1 / X.T i + X.h i / X.T i)
  have hforce : Tendsto force atTop (𝓝 0) := by
    have lim := ((X.time_unbounded.const_div_atTop 1).add
      (X.radius_small localEst)).const_mul (p.A / p.κ)
    simpa [force] using lim
  refine contraction (div_nonneg p.dnn p.κpos.le) ((div_lt_one p.κpos).mpr p.dlt)
    (fun i => div_nonneg (X.wnn i) (X.time_pos i).le) ?_ hforce
  intro i
  refine (div_le_div_of_nonneg_right (localEst.count i (X.all_ready localEst i))
    (X.time_pos (i+1)).le).trans ?_
  rw [X.geometric]
  unfold force
  apply le_of_eq
  field_simp [p.κpos.ne', (X.time_pos i).ne']

/-- Main single-input conclusion. The three limits involve no initial
smallness assumption at an order above r₀. -/
theorem adaptive_bootstrap (localEst : X.LocalBounds) :
    (∀ i, X.Ready i) ∧
    (∀ r, p.r₀ ≤ r → ∀ᶠ i in atTop, X.Good i r) ∧
    Tendsto X.order atTop atTop ∧
    Tendsto (fun i => log ↑(X.H i) / X.T i) atTop (𝓝 0) ∧
    Tendsto (fun i => X.w i / X.T i) atTop (𝓝 0) :=
  ⟨X.all_ready localEst, fun _ hr => X.eventually_good localEst hr,
    X.order_unbounded localEst, X.radius_small localEst, X.width_small localEst⟩

end Tower
end HaefligerThurston.Bootstrap
