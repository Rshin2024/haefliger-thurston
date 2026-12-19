import BootstrapArray
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Scalar consequences of interpolation

An array of variation norms is assumed to satisfy the usual two-endpoint
interpolation inequality, the order-one decay and the same high-order
formula as one step of the tower. We deduce exponential decay at each
fixed order, summability, and a version uniform off finite sets of pairs.
-/

noncomputable section
open Real Filter
open scoped Topology

namespace HaefligerThurston.Bootstrap

def weight (h r : ℕ) : ℝ := ↑(h-1) / ↑(r-1)
def Parameters.gross (p : Parameters) : ℝ := p.C + 2 + (2*p.D+1)

lemma weight_interval {h r : ℕ} (hr : 1 < r) (le : h ≤ r) :
    0 ≤ weight h r ∧ weight h r ≤ 1 := by
  have pos : 0 < (↑(r-1) : ℝ) := by exact_mod_cast (show 0 < r-1 by omega)
  exact ⟨div_nonneg (Nat.cast_nonneg _) pos.le, (div_le_one pos).mpr
    (Nat.cast_le.mpr (Nat.sub_le_sub_right le _))⟩

lemma choose_order (p : Parameters) (h : ℕ) :
    ∃ r, p.r₀ ≤ r ∧ h ≤ r ∧ weight h r * (p.gross + 1/3) ≤ 1/10 := by
  have den : Tendsto (fun r : ℕ => (↑(r-1) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_sub_atTop_nat 1)
  have lim := (den.const_div_atTop ↑(h-1)).mul_const (p.gross + 1/3)
  rw [zero_mul] at lim
  exact ((eventually_ge_atTop p.r₀).and ((eventually_ge_atTop h).and
    (lim.eventually_le_const (by norm_num : (0:ℝ) < 1/10)))).exists

namespace Tower

variable {p : Parameters} (X : Tower p)

/-- The function K is the logarithm of the interpolation constant.
It may depend arbitrarily on the pair of derivative orders. -/
structure Variations (v : ℕ → ℕ → ℝ) (K : ℕ → ℕ → ℝ) : Prop where
  nn : ∀ i r, 0 ≤ v i r
  low : ∀ i, v i 1 ≤ exp (-X.T i / 3)
  high : ∀ i, X.Ready i → ∀ r, p.r₀ ≤ r → v i r ≤ X.upper i r
  interpolation : ∀ i h r, 1 ≤ h → h ≤ r → p.r₀ ≤ r →
    v i h ≤ exp (K h r) * (v i 1)^(1-weight h r) * (v i r)^(weight h r)

variable {v K : ℕ → ℕ → ℝ}

lemma upper_of_good {i r : ℕ} (good : X.Good i r) (cheap : (r : ℝ)*p.cost ≤ X.T i) :
    X.upper i r ≤ exp (p.gross * X.T i) := by
  have hp := X.power_cost good.2.1 (X.order_ge good) (Nat.le_succ r) cheap
  have b := X.upper_bound good.2.2.2 hp (le_refl (0 : ℝ))
    (by simpa using good.2.2.1)
  rwa [add_zero] at b

/-- A finite-stage form, also usable at r = r₀ from the very first step. -/
lemma interpolate_at (est : X.LocalBounds) (var : X.Variations v K) {i h r : ℕ}
    (hh : 1 ≤ h) (le : h ≤ r) (angle : weight h r * (p.gross + 1/3) ≤ 1/10)
    (good : X.Good i r) (cheap : (r : ℝ)*p.cost ≤ X.T i)
    (absorb : 10 * K h r ≤ X.T i) : v i h ≤ exp (-X.T i / 10) := by
  have hr := good.2.1
  have ⟨w0,w1⟩ := weight_interval (by have := p.orderLarge; omega : 1 < r) le
  have low := rpow_le_rpow (var.nn i 1) (var.low i) (sub_nonneg.mpr w1)
  have high := rpow_le_rpow (var.nn i r)
    ((var.high i (X.all_ready est i) r hr).trans (X.upper_of_good good cheap)) w0
  refine (var.interpolation i h r hh le hr).trans ?_
  refine (mul_le_mul (mul_le_mul_of_nonneg_left low (exp_pos _).le) high
    (rpow_nonneg (var.nn i r) _) (by positivity)).trans ?_
  rw [← exp_mul, ← exp_mul, ← exp_add, ← exp_add, exp_le_exp]
  linarith [mul_le_mul_of_nonneg_right angle (X.time_pos i).le, X.time_pos i]

lemma interpolate_from_start (est : X.LocalBounds) (var : X.Variations v K)
    {h : ℕ} (hh : 1 ≤ h) (le : h ≤ p.r₀)
    (angle : weight h p.r₀ * (p.gross + 1/3) ≤ 1/10)
    (absorb : 10 * K h p.r₀ ≤ X.T 0) (i : ℕ) : v i h ≤ exp (-X.T i / 10) :=
  X.interpolate_at est var hh le angle (X.all_ready est i).base
    (X.roundBase.trans (X.time_mono (Nat.zero_le i)))
    (absorb.trans (X.time_mono (Nat.zero_le i)))

/-- The eventual exponent is common to all fixed orders. Only the stage
at which the estimate starts depends on the order. -/
theorem variation_decay (est : X.LocalBounds) (var : X.Variations v K)
    {h : ℕ} (hh : 1 ≤ h) : ∀ᶠ i in atTop, v i h ≤ exp (-X.T i / 10) := by
  obtain ⟨r,hr,le,angle⟩ := choose_order p h
  filter_upwards [X.eventually_good est hr,
    X.time_unbounded.eventually_ge_atTop ((r : ℝ)*p.cost),
    X.time_unbounded.eventually_ge_atTop (10*K h r)] with i good cheap absorb
  exact X.interpolate_at est var hh le angle good cheap absorb

lemma time_ge_index (i : ℕ) : (i : ℝ) ≤ X.T i := by
  have h : 2 < p.κ := by
    by_contra! h
    linarith [mul_le_mul_of_nonneg_left h p.Bpos.le, p.rawMargin, p.highMargin, p.Nnn, p.Cnn]
  induction i with
  | zero => simpa using (X.time_pos 0).le
  | succ i ih =>
    rw [X.geometric, Nat.cast_succ]
    linarith [mul_le_mul_of_nonneg_right h.le (X.time_pos i).le, X.time_large i]

theorem variation_summable (est : X.LocalBounds) (var : X.Variations v K)
    {h : ℕ} (hh : 1 ≤ h) : Summable (fun i => v i h) := by
  have geom := summable_geometric_of_lt_one (exp_pos (-1/10)).le
    (exp_lt_one_iff.mpr (by norm_num))
  refine geom.of_norm_bounded_eventually_nat ?_
  filter_upwards [X.variation_decay est var hh] with i hi
  rw [Real.norm_of_nonneg (var.nn i h), ← exp_nat_mul]
  exact hi.trans (exp_le_exp.mpr (by linarith [X.time_ge_index i]))

end Tower

/-- Input estimates uniform in each fixed derivative order imply the same
variation decay off a finite set of input-stage pairs. -/
theorem array_variation_decay {p : Parameters} (Y : ℕ → Tower p)
    {v : ℕ → ℕ → ℕ → ℝ} {K : ℕ → ℕ → ℝ}
    (est : ∀ j, (Y j).LocalBounds) (var : ∀ j, (Y j).Variations (v j) K)
    (init : ∀ r, p.r₀ ≤ r → ∀ᶠ j in atTop,
      (Y j).Good 0 r ∧ (r : ℝ)*p.cost ≤ (Y j).T 0)
    (times : Tendsto (fun j => (Y j).T 0) atTop atTop)
    {h : ℕ} (hh : 1 ≤ h) :
    ∀ᶠ z : ℕ × ℕ in cofinite, v z.1 z.2 h ≤ exp (-(Y z.1).T z.2 / 10) := by
  obtain ⟨r,hr,le,angle⟩ := choose_order p h
  refine eventually_pairs (P := fun j i => v j i h ≤ exp (-(Y j).T i / 10))
    (fun j => (Y j).variation_decay (est j) (var j) hh) ?_
  filter_upwards [init r hr, times.eventually_ge_atTop (10*K h r)] with j start absorb
  intro i
  have good := (Y j).preserve_initial (est j) start.1 start.2 i
  exact (Y j).interpolate_at (est j) (var j) hh le angle good
    (start.2.trans ((Y j).time_mono (Nat.zero_le i)))
    (absorb.trans ((Y j).time_mono (Nat.zero_le i)))

end HaefligerThurston.Bootstrap
