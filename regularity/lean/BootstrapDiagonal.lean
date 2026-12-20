import BootstrapArray

/-!
# Choosing a simultaneous starting order from fixed-order input data

For a fixed trial m, take δ = m+1 and q = r₀+(m+1)². At the corresponding
initial time bⱼδ only finitely many derivative bounds have to hold. A finite
search chooses m slowly enough. No estimates on an already constructed
tower are used in this search.
-/

noncomputable section
open Real Filter
open scoped Topology

namespace HaefligerThurston.Bootstrap

lemma slow_diagonal (P : ℕ → ℕ → Prop) (fixed : ∀ m, ∀ᶠ j in atTop, P j m) :
    ∃ k : ℕ → ℕ, Tendsto k atTop atTop ∧ ∀ᶠ j in atTop, P j (k j) := by
  classical
  refine ⟨fun j => Nat.findGreatest (P j) j, tendsto_atTop.mpr ?_, ?_⟩
  · intro m
    filter_upwards [fixed m, eventually_ge_atTop m] with j hj le
    exact Nat.le_findGreatest le hj
  · filter_upwards [fixed 0] with j hj
    exact Nat.findGreatest_spec (Nat.zero_le j) hj

namespace Diagonal

def ratio (m : ℕ) : ℝ := ↑(m+1)
def order (p : Parameters) (m : ℕ) : ℕ := p.r₀ + (m+1)^2
def time (b : ℕ → ℕ) (j m : ℕ) := (b j : ℝ) * ratio m

lemma ratio_pos (m : ℕ) : 0 < ratio m := by unfold ratio; positivity

lemma order_base (p : Parameters) (m : ℕ) : p.r₀ ≤ order p m := Nat.le_add_right _ _

lemma order_growth (p : Parameters) {k : ℕ → ℕ} (diverges : Tendsto k atTop atTop) :
    Tendsto (fun j => order p (k j)) atTop atTop := by
  apply tendsto_atTop_mono _ diverges
  intro j
  unfold order
  have := Nat.le_self_pow (by decide : 2 ≠ 0) (k j + 1)
  omega

lemma ratio_growth {k : ℕ → ℕ} (diverges : Tendsto k atTop atTop) :
    Tendsto (fun j => ratio (k j)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp ((tendsto_add_atTop_nat 1).comp diverges)

lemma ratio_order_bound (p : Parameters) (m : ℕ) :
    ratio m / ↑(order p m - p.s) ≤ 1 / ratio m := by
  rw [div_le_div_iff₀ (p.den_pos (order_base p m)) (ratio_pos m), one_mul, ← pow_two]
  unfold ratio
  rw [← Nat.cast_pow, Nat.cast_le]
  have := p.orderLarge
  unfold order
  omega

/-- Each numerical target is imposed only at the starting time. The three
bounds by 1/δ are a convenient way to force the desired little-o conditions. -/
structure Trial (p : Parameters) (b : ℕ → ℕ) (M : ℕ → ℕ → ℝ)
    (c err : ℕ → ℝ) (a : ℝ) (j m : ℕ) : Prop where
  small : err j ≤ exp (-a * time b j m)
  through : ∀ r, r ≤ order p m → M j r ≤ 1 ∧ c r ≤ exp (time b j m) ∧
    (r : ℝ)*p.cost ≤ time b j m
  cap : order p m ≤ ⌊time b j m⌋₊
  slowOrder : (order p m : ℝ) / time b j m ≤ 1 / ratio m
  slowTime : ratio m / time b j m ≤ 1 / ratio m
  slowLog : ratio m * ((1 + log (time b j m)) / time b j m) ≤ 1 / ratio m

variable {p : Parameters} {b : ℕ → ℕ} {M : ℕ → ℕ → ℝ} {c err : ℕ → ℝ} {a : ℝ}

/-- The input diameter is rapidly small relative to b. At every fixed
order the initial norm is eventually at most one. No simultaneous bound
on the derivative orders is assumed. -/
theorem choose_start (p : Parameters) (c : ℕ → ℝ) (a : ℝ)
    (proper : Tendsto b atTop atTop)
    (rapid : ∀ R : ℝ, ∀ᶠ j in atTop, err j ≤ exp (-R * ↑(b j)))
    (fixed : ∀ r, ∀ᶠ j in atTop, M j r ≤ 1) :
    ∃ k : ℕ → ℕ, Tendsto k atTop atTop ∧
      ∀ᶠ j in atTop, Trial p b M c err a j (k j) := by
  apply slow_diagonal (Trial p b M c err a)
  intro m
  let t := fun j => time b j m
  have unbounded : Tendsto t atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp proper).atTop_mul_const (ratio_pos m)
  have small : ∀ᶠ j in atTop, err j ≤ exp (-a * t j) := by
    filter_upwards [rapid (a * ratio m)] with j hj
    change err j ≤ exp (-a * ((b j : ℝ) * ratio m))
    convert hj using 2
    ring
  have finite : ∀ᶠ j in atTop, ∀ r ∈ Set.Iic (order p m),
      M j r ≤ 1 ∧ c r ≤ exp (t j) ∧ (r : ℝ)*p.cost ≤ t j := by
    apply (eventually_all_finite (Set.finite_Iic _)).mpr
    intro r _
    filter_upwards [fixed r, unbounded.eventually_ge_atTop (c r),
      unbounded.eventually_ge_atTop ((r : ℝ) * p.cost)] with j h₁ h₂ h₃
    exact ⟨h₁, h₂.trans (by linarith [add_one_le_exp (t j)]), h₃⟩
  have logsmall : Tendsto (fun j => ratio m * ((1+log (t j)) / t j)) atTop (𝓝 0) := by
    have loglim : Tendsto (fun j => log (t j) / t j) atTop (𝓝 0) :=
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp unbounded
    simpa [add_div] using ((unbounded.const_div_atTop 1).add loglim).const_mul (ratio m)
  have invpos : 0 < 1 / ratio m := one_div_pos.mpr (ratio_pos m)
  filter_upwards [small, finite, unbounded.eventually_ge_atTop ↑(order p m),
    (unbounded.const_div_atTop ↑(order p m)).eventually_le_const invpos,
    (unbounded.const_div_atTop (ratio m)).eventually_le_const invpos,
    logsmall.eventually_le_const invpos] with j h₁ h₂ h₃ h₄ h₅ h₆
  exact ⟨h₁, h₂, Nat.le_floor h₃, h₄, h₅, h₆⟩

/-- Relating actual towers to the selected starting data. Finite exceptional
inputs may be dropped or separately replaced by qualifying examples. -/
structure Matches (Y : ℕ → Tower p) (b : ℕ → ℕ) (M : ℕ → ℕ → ℝ)
    (c : ℕ → ℝ) (k : ℕ → ℕ) (W : ℝ) (j : ℕ) : Prop where
  scale : (Y j).T 0 = time b j (k j)
  base : (Y j).M 0 = M j
  const : (Y j).c = c
  cap : ⌊(Y j).T 0⌋₊ ≤ (Y j).cap 0
  width : (Y j).w 0 ≤ W

variable {Y : ℕ → Tower p} {k : ℕ → ℕ} {W : ℝ}

lemma initial_good {j r : ℕ} (trial : Trial p b M c err a j (k j))
    (fit : Matches Y b M c k W j) (hr : p.r₀ ≤ r) (hq : r ≤ order p (k j)) :
    (Y j).Good 0 r ∧ (r : ℝ) * p.cost ≤ (Y j).T 0 := by
  have ⟨hnorm, bound, cheap⟩ := trial.through r hq
  have cap := fit.cap
  rw [fit.scale] at cap
  refine ⟨⟨hq.trans (trial.cap.trans cap), hr, ?_, ?_⟩, fit.scale.symm ▸ cheap⟩
  · rw [fit.base]
    exact hnorm.trans (one_le_exp_iff.mpr (mul_pos p.Bpos ((Y j).time_pos 0)).le)
  · rw [fit.const, fit.scale]; exact bound

/-- The numerical hypotheses of the array and level theorems now follow
from the choice of trial and bounded initial logarithmic width. -/
theorem schedule_of_trials (diverges : Tendsto k atTop atTop)
    (trials : ∀ᶠ j in atTop, Trial p b M c err a j (k j))
    (fits : ∀ᶠ j in atTop, Matches Y b M c k W j) :
    Schedule Y (fun j => ratio (k j)) (fun j => order p (k j)) ∧
    (∀ r, p.r₀ ≤ r → ∀ᶠ j in atTop,
      (Y j).Good 0 r ∧ (r : ℝ)*p.cost ≤ (Y j).T 0) ∧
    Tendsto (fun j => (order p (k j) : ℝ) / (Y j).T 0) atTop (𝓝 0) := by
  have invsmall := (ratio_growth diverges).const_div_atTop 1
  have ts : Tendsto (fun j => ratio (k j) / (Y j).T 0) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds invsmall
      (Eventually.of_forall fun j => (div_pos (ratio_pos _) ((Y j).time_pos 0)).le) ?_
    filter_upwards [trials, fits] with j h f
    rw [f.scale]
    exact h.slowTime
  refine ⟨⟨fun _ => ratio_pos _, ?_, ?_, ts, ?_, ?_⟩, ?_, ?_⟩
  · filter_upwards [trials, fits] with j h f
    exact initial_good h f (order_base _ _) (le_refl _)
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds invsmall
      (Eventually.of_forall fun j =>
        div_nonneg (ratio_pos _).le (Nat.cast_nonneg _))
      (Eventually.of_forall fun j => ratio_order_bound p _)
  · have lim := ts.const_mul W
    rw [mul_zero] at lim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
      (Eventually.of_forall fun j => mul_nonneg (ratio_pos _).le
        (div_nonneg ((Y j).wnn 0) ((Y j).time_pos 0).le)) ?_
    filter_upwards [fits] with j f
    calc
      _ ≤ ratio (k j) * (W / (Y j).T 0) :=
        mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right f.width ((Y j).time_pos 0).le) (ratio_pos _).le
      _ = _ := by ring
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds invsmall
      (Eventually.of_forall fun j => (mul_pos (ratio_pos _) ((Y j).clock_pos 0)).le) ?_
    filter_upwards [trials, fits] with j h f
    unfold Tower.clock
    rw [f.scale]
    exact h.slowLog
  · intro r hr
    filter_upwards [trials, fits, (order_growth p diverges).eventually_ge_atTop r]
      with j h f hg
    exact initial_good h f hr hg
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds invsmall
      (Eventually.of_forall fun j => div_nonneg (Nat.cast_nonneg _) ((Y j).time_pos 0).le) ?_
    filter_upwards [trials, fits] with j h f
    rw [f.scale]
    exact h.slowOrder

end Diagonal
end HaefligerThurston.Bootstrap
