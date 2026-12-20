import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

/-!
# Adaptive Fourier cutoffs and a high-order bootstrap

The scalar argument in the proof of the tower theorem. The only dynamical
inequalities in the hypotheses (`LocalBounds`) are conditional one-step
estimates. In particular there is no assumption that any order above the
initial order has a controlled norm, even at the initial time.

`M i r` is the nonnegative norm at stage i, order r. The positive scale
`T` is geometric. `w` is a nonnegative logarithmic size, normalized so its
target upper bound is T. One can take a maximum of finitely many logarithmic
sizes divided by their respective allowed coefficients. `c r` bounds the
constants at a fixed derivative order for both the raw Fourier estimates
and high norm estimates. The dependence of c on r is arbitrary.
-/

noncomputable section
open Filter Real
open scoped Topology

namespace HaefligerThurston.Bootstrap

/-- Numerical margins. F is the fixed factor between the two cutoffs.
The inequalities allow all fixed constants to be chosen before r₀. -/
structure Parameters where
  κ : ℝ
  B : ℝ
  C : ℝ
  D : ℝ
  N : ℝ
  F : ℝ
  ε : ℝ
  A : ℝ
  d : ℝ
  s : ℕ
  r₀ : ℕ
  grow : 1 < κ
  Bpos : 0 < B
  Cnn : 0 ≤ C
  Nnn : 0 ≤ N
  Fge : 1 ≤ F
  εpos : 0 < ε
  Ann : 0 ≤ A
  dnn : 0 ≤ d
  dlt : d < κ
  rawMargin : B + C + 2 + 2*N ≤ D
  highMargin : C + 2 + (2*D+1) < B*κ
  widthMargin : d + A*(ε+ε) ≤ κ
  orderLarge : 2*s+2 < r₀
  radiusMargin : D / ↑(r₀-s) ≤ ε/2

namespace Parameters

variable (p : Parameters)

def cost : ℝ := log (4*p.F)

lemma κpos : 0 < p.κ := lt_trans zero_lt_one p.grow

lemma Dpos : 0 < p.D := by
  linarith [p.rawMargin, p.Bpos, p.Cnn, p.Nnn]

lemma B_le : p.B ≤ 2*p.D+1 := by
  linarith [p.rawMargin, p.Bpos, p.Cnn, p.Nnn]

lemma cost_nn : 0 ≤ p.cost := log_nonneg (by linarith [p.Fge])

lemma den_pos {r : ℕ} (h : p.r₀ ≤ r) : 0 < (↑(r-p.s) : ℝ) := by
  have := p.orderLarge
  exact_mod_cast (show 0 < r - p.s by omega)

lemma den_bound {r : ℕ} (h : p.r₀ ≤ r) :
    (↑(r+1) : ℝ) ≤ 2 * ↑(r-p.s) := by
  have := p.orderLarge
  exact_mod_cast (show r+1 ≤ 2*(r-p.s) by omega)

end Parameters

/-- No recursion is imposed in the data. The cap can be r₀+i or, for arrays,
r₀+i plus a nonnegative initial offset. -/
structure Tower (p : Parameters) where
  T : ℕ → ℝ
  M : ℕ → ℕ → ℝ
  c : ℕ → ℝ
  w : ℕ → ℝ
  cap : ℕ → ℕ
  Mnn : ∀ i r, 0 ≤ M i r
  cnn : ∀ r, 0 ≤ c r
  wnn : ∀ i, 0 ≤ w i
  geometric : ∀ i, T (i+1) = p.κ * T i
  large : 2 ≤ T 0
  cheap : 1 ≤ p.ε * T 0
  roundSmall : p.cost ≤ (p.ε/2)*T 0
  roundBase : (p.r₀ : ℝ)*p.cost ≤ T 0
  capBase : p.r₀ ≤ cap 0
  capMono : Monotone cap
  capUnbounded : Tendsto cap atTop atTop
  initNorm : M 0 p.r₀ ≤ exp (p.B * T 0)
  initConst : c p.r₀ ≤ exp (T 0)
  initWidth : w 0 ≤ T 0

namespace Tower

variable {p : Parameters} (X : Tower p)

/-- Conditions tested in the finite search. -/
def Eligible (i r : ℕ) : Prop :=
  p.r₀ ≤ r ∧ X.M i r ≤ exp (p.B * X.T i) ∧ X.c r ≤ exp (X.T i)

def Good (i r : ℕ) : Prop := r ≤ X.cap i ∧ X.Eligible i r

open scoped Classical in
def order (i : ℕ) := Nat.findGreatest (X.Eligible i) (X.cap i)

def exponent (i : ℕ) : ℝ := p.D * X.T i / ↑(X.order i - p.s)
def L (i : ℕ) : ℕ := ⌈exp (X.exponent i)⌉₊
def H (i : ℕ) : ℕ := ⌈p.F * ↑(X.L i)⌉₊
def h (i : ℕ) : ℝ := log ↑(X.H i)

/-- Raw tail ≤ exp(-2NT), with the positive power of L cleared.
Importantly the raw expression contains no power of H. -/
def Tail (i : ℕ) : Prop :=
  X.c (X.order i) * exp (p.C * X.T i) * (1 + X.M i (X.order i)) ≤
    exp (-2*p.N * X.T i) * (↑(X.L i) : ℝ)^(X.order i - p.s)

/-- Prerequisites for making a step. They will be proved at every stage. -/
structure Ready (i : ℕ) : Prop where
  base : X.Good i p.r₀
  width : X.w i ≤ X.T i
  selected : X.Good i (X.order i)
  radius : X.h i ≤ p.ε * X.T i
  tail : X.Tail i

/-- The analytic and counting inputs, required only when the step is ready. -/
structure LocalBounds : Prop where
  high : ∀ i, X.Ready i → ∀ r, p.r₀ ≤ r →
    X.M (i+1) r ≤ X.c r * exp (p.C * X.T i) *
      (1 + X.M i r + (↑(X.H i) : ℝ)^r)
  count : ∀ i, X.Ready i → X.w (i+1) ≤ p.d * X.w i + p.A * (1 + X.h i)

lemma time_formula (i : ℕ) : X.T i = p.κ^i * X.T 0 := by
  induction i with
  | zero => simp
  | succ i ih => rw [X.geometric, ih, pow_succ]; ring

lemma time_pos (i : ℕ) : 0 < X.T i := by
  rw [X.time_formula]
  exact mul_pos (pow_pos p.κpos _) (by linarith [X.large])

lemma time_mono : Monotone X.T := by
  apply monotone_nat_of_le_succ
  intro i
  rw [X.geometric]
  exact le_mul_of_one_le_left (X.time_pos i).le p.grow.le

lemma time_large (i : ℕ) : 2 ≤ X.T i :=
  X.large.trans (X.time_mono (Nat.zero_le i))

lemma exp_time (i : ℕ) : 3 ≤ exp (X.T i) :=
  le_trans (by linarith [X.time_large i]) (add_one_le_exp _)

lemma time_unbounded : Tendsto X.T atTop atTop := by
  have ht := (tendsto_pow_atTop_atTop_of_one_lt p.grow).atTop_mul_const (X.time_pos 0)
  exact ht.congr fun i => (X.time_formula i).symm

lemma order_ge {i r : ℕ} (g : X.Good i r) : r ≤ X.order i := by
  classical
  unfold order
  exact Nat.le_findGreatest g.1 g.2

lemma order_good {i r : ℕ} (g : X.Good i r) : X.Good i (X.order i) := by
  classical
  unfold Good order
  exact ⟨Nat.findGreatest_le _, Nat.findGreatest_spec g.1 g.2⟩

lemma h_nn (i : ℕ) : 0 ≤ X.h i := log_natCast_nonneg _

lemma exponent_nn (i : ℕ) : 0 ≤ X.exponent i :=
  div_nonneg (mul_pos p.Dpos (X.time_pos i)).le (Nat.cast_nonneg _)

lemma L_ge (i : ℕ) : 1 ≤ (X.L i : ℝ) := by
  exact le_trans (one_le_exp_iff.mpr (X.exponent_nn i)) (Nat.le_ceil _)

lemma H_ge (i : ℕ) : 1 ≤ (X.H i : ℝ) :=
  le_trans (one_le_mul_of_one_le_of_one_le p.Fge (X.L_ge i)) (Nat.le_ceil _)

private lemma rounded {z : ℝ} (hz : 1 ≤ z) : (↑⌈z⌉₊ : ℝ) ≤ 2*z := by
  exact (Nat.ceil_lt_add_one (by linarith : 0 ≤ z)).le.trans (by linarith)

/-- Both ceilings together cost at most log(4F), independent of the order. -/
lemma h_bound (i : ℕ) : X.h i ≤ X.exponent i + p.cost := by
  have hF : 0 < p.F := by linarith [p.Fge]
  have hL : (X.L i : ℝ) ≤ 2 * exp (X.exponent i) :=
    rounded (one_le_exp_iff.mpr (X.exponent_nn i))
  have hH : (X.H i : ℝ) ≤ 2 * (p.F * ↑(X.L i)) :=
    rounded (one_le_mul_of_one_le_of_one_le p.Fge (X.L_ge i))
  calc
    X.h i ≤ log (exp (X.exponent i) * (4 * p.F)) := by
      apply log_le_log (lt_of_lt_of_le zero_lt_one (X.H_ge i))
      refine hH.trans ?_
      have h := mul_le_mul_of_nonneg_left hL hF.le
      linarith
    _ = X.exponent i + p.cost := by
      rw [log_mul (by positivity) (by positivity), log_exp]; rfl

/-- This estimate only needs a lower bound on the selected order. -/
lemma h_of_order {i r : ℕ} (hr : p.r₀ ≤ r) (hle : r ≤ X.order i) :
    X.h i ≤ (p.D / ↑(r-p.s)) * X.T i + p.cost := by
  refine (X.h_bound i).trans (add_le_add_left ?_ _)
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_left (mul_pos p.Dpos (X.time_pos i)).le
    (p.den_pos hr) (Nat.cast_le.mpr (Nat.sub_le_sub_right hle _))

lemma radius_ready {i : ℕ} (g : X.Good i p.r₀) : X.h i ≤ p.ε*X.T i := by
  have a := X.h_of_order (le_refl _) (X.order_ge g)
  have b := mul_le_mul_of_nonneg_right p.radiusMargin (X.time_pos i).le
  have c := mul_le_mul_of_nonneg_left (X.time_mono (Nat.zero_le i))
    (show 0 ≤ p.ε/2 by linarith [p.εpos])
  linarith [X.roundSmall]

/-- An order r already selected or surpassed controls even the next power.
The condition on the rounding cost is needed only for this fixed power. -/
lemma power_cost {i r q : ℕ} (hr : p.r₀ ≤ r) (hle : r ≤ X.order i)
    (hq : q ≤ r+1) (hc : (q : ℝ)*p.cost ≤ X.T i) :
    (q : ℝ)*X.h i ≤ (2*p.D+1)*X.T i := by
  have hq' : (q : ℝ) ≤ 2 * ↑(r-p.s) :=
    le_trans (Nat.cast_le.mpr hq) (p.den_bound hr)
  have coeff : (q : ℝ) * (p.D / ↑(r-p.s)) ≤ 2*p.D := by
    rw [← mul_div_assoc, div_le_iff₀ (p.den_pos hr)]
    have := mul_le_mul_of_nonneg_right hq' p.Dpos.le
    linarith
  have h := mul_le_mul_of_nonneg_left (X.h_of_order hr hle) (Nat.cast_nonneg q)
  have b := mul_le_mul_of_nonneg_right coeff (X.time_pos i).le
  linarith

private lemma overhead {a b c u t : ℝ} (ha : a ≤ exp u) (hb : b ≤ exp u)
    (hc : c ≤ exp u) (ht : 3 ≤ exp t) :
    a+b+c ≤ exp (t+u) := by
  rw [exp_add]
  linarith [mul_le_mul_of_nonneg_right ht (exp_pos u).le]

lemma raw_power {i : ℕ} (g : X.Good i (X.order i)) :
    exp (p.D * X.T i) ≤ (X.L i : ℝ)^(X.order i - p.s) := by
  have hd := p.den_pos g.2.1
  have he : (↑(X.order i - p.s) : ℝ) * X.exponent i = p.D * X.T i := by
    unfold exponent
    field_simp
  rw [← he, exp_nat_mul]
  exact pow_le_pow_left₀ (exp_pos _).le (Nat.le_ceil _) _

lemma tail_ready {i : ℕ} (g : X.Good i (X.order i)) : X.Tail i := by
  have hm : 1 + X.M i (X.order i) ≤ exp (X.T i + p.B*X.T i) := by
    have h := overhead (one_le_exp_iff.mpr (mul_pos p.Bpos (X.time_pos i)).le)
      g.2.2.1 (exp_pos _).le (X.exp_time i)
    rwa [add_zero] at h
  calc
    X.c (X.order i) * exp (p.C * X.T i) * (1 + X.M i (X.order i))
        ≤ exp (X.T i) * exp (p.C * X.T i) * exp (X.T i + p.B*X.T i) := by
            exact mul_le_mul (mul_le_mul_of_nonneg_right g.2.2.2 (exp_pos _).le)
              hm (by linarith [X.Mnn i (X.order i)]) (by positivity)
    _ ≤ exp (-2*p.N * X.T i) * exp (p.D * X.T i) := by
      rw [← exp_add, ← exp_add, ← exp_add, exp_le_exp]
      linarith [mul_le_mul_of_nonneg_right p.rawMargin (X.time_pos i).le]
    _ ≤ _ := mul_le_mul_of_nonneg_left (X.raw_power g) (exp_pos _).le

lemma make_ready {i : ℕ} (base : X.Good i p.r₀) (width : X.w i ≤ X.T i) :
    X.Ready i := by
  have sel := X.order_good base
  exact ⟨base, width, sel, X.radius_ready base, X.tail_ready sel⟩

/-- The shared high-order bound for the next input and intermediate terms. -/
def upper (i q : ℕ) :=
  X.c q * exp (p.C * X.T i) * (1 + X.M i q + (↑(X.H i) : ℝ)^q)

lemma upper_bound {i q : ℕ} (hc : X.c q ≤ exp (X.T i))
    (hp : (q : ℝ)*X.h i ≤ (2*p.D+1)*X.T i)
    {E : ℝ} (he : 0 ≤ E) (hm : X.M i q ≤ exp (p.B * X.T i + E)) :
    X.upper i q ≤ exp ((p.C+2+(2*p.D+1))*X.T i + E) := by
  let u := (2*p.D+1)*X.T i + E
  have hu : p.B*X.T i + E ≤ u :=
    add_le_add_left (mul_le_mul_of_nonneg_right p.B_le (X.time_pos i).le) E
  have h1 : 1 ≤ exp u := one_le_exp_iff.mpr
    (le_trans (add_nonneg (mul_pos p.Bpos (X.time_pos i)).le he) hu)
  have hpow : (X.H i : ℝ)^q ≤ exp u := by
    have hh : 0 < (X.H i : ℝ) := lt_of_lt_of_le zero_lt_one (X.H_ge i)
    have eq : exp ((q : ℝ)*X.h i) = (X.H i : ℝ)^q := by
      unfold h
      rw [exp_nat_mul, exp_log hh]
    rw [← eq, exp_le_exp]
    exact hp.trans (le_add_of_nonneg_right he)
  have hsum := overhead h1 (hm.trans (exp_le_exp.mpr hu)) hpow (X.exp_time i)
  calc
    X.upper i q ≤ exp (X.T i) * exp (p.C * X.T i) * exp (X.T i + u) := by
      have hn := X.Mnn i q
      exact mul_le_mul (mul_le_mul_of_nonneg_right hc (exp_pos _).le)
        hsum (by positivity) (by positivity)
    _ = _ := by
      rw [← exp_add, ← exp_add]
      unfold u
      congr 1
      ring

/-- The additive excess E need not be small. A fixed E suffices to handle
arbitrarily large finite norms at the first stage where this lemma is used. -/
lemma advance_norm (localEst : X.LocalBounds) {i q : ℕ} (ready : X.Ready i)
    (hq : p.r₀ ≤ q) (hc : X.c q ≤ exp (X.T i))
    (hp : (q : ℝ)*X.h i ≤ (2*p.D+1)*X.T i)
    {E : ℝ} (he : 0 ≤ E) (hm : X.M i q ≤ exp (p.B * X.T i + E)) :
    X.M (i+1) q ≤ exp ((p.C+2+(2*p.D+1))*X.T i + E) := by
  exact (localEst.high i ready q hq).trans (X.upper_bound hc hp he hm)

/-- Each good order persists provided its fixed rounding cost fits the scale.
No hypothesis on any higher norm is used here. -/
lemma keep_good (localEst : X.LocalBounds) {i q : ℕ} (ready : X.Ready i)
    (good : X.Good i q) (cheap : (q : ℝ)*p.cost ≤ X.T i) : X.Good (i+1) q := by
  have hp := X.power_cost good.2.1 (X.order_ge good) (Nat.le_succ q) cheap
  have h := X.advance_norm localEst ready good.2.1 good.2.2.2 hp
    (le_refl (0 : ℝ)) (by simpa using good.2.2.1)
  refine ⟨good.1.trans (X.capMono (Nat.le_succ i)), good.2.1, ?_,
    good.2.2.2.trans (exp_le_exp.mpr (X.time_mono (Nat.le_succ i)))⟩
  refine h.trans (exp_le_exp.mpr ?_)
  rw [X.geometric, add_zero, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right p.highMargin.le (X.time_pos i).le

lemma keep_width (localEst : X.LocalBounds) {i : ℕ} (ready : X.Ready i) :
    X.w (i+1) ≤ X.T (i+1) := by
  have small : 1 ≤ p.ε * X.T i :=
    X.cheap.trans (mul_le_mul_of_nonneg_left (X.time_mono (Nat.zero_le i)) p.εpos.le)
  refine (localEst.count i ready).trans ?_
  rw [X.geometric]
  linarith [mul_le_mul_of_nonneg_left ready.width p.dnn,
    mul_le_mul_of_nonneg_left (add_le_add small ready.radius) p.Ann,
    mul_le_mul_of_nonneg_right p.widthMargin (X.time_pos i).le]

theorem all_ready (localEst : X.LocalBounds) (i : ℕ) : X.Ready i := by
  induction i with
  | zero =>
    exact X.make_ready ⟨X.capBase, le_refl _, X.initNorm, X.initConst⟩ X.initWidth
  | succ i ih =>
    exact X.make_ready (X.keep_good localEst ih ih.base
      (X.roundBase.trans (X.time_mono (Nat.zero_le i)))) (X.keep_width localEst ih)

/-- The simultaneous version can start at a much higher order. -/
theorem preserve_initial (localEst : X.LocalBounds) {q : ℕ} (good : X.Good 0 q)
    (cheap : (q : ℝ)*p.cost ≤ X.T 0) (i : ℕ) : X.Good i q := by
  induction i with
  | zero => exact good
  | succ i ih =>
    exact X.keep_good localEst (X.all_ready localEst i) ih
      (cheap.trans (X.time_mono (Nat.zero_le i)))

end Tower
end HaefligerThurston.Bootstrap
