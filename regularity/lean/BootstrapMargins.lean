import BootstrapConstruction

/-!
# Consistency of the scalar margins and input to the width recurrence

The radius threshold can be arbitrarily small. The prescribed order lower
bound is arbitrary. The counting constants need no relation to κ apart
from the power d of the old width. For the counting inequality the two
widths may use different positive normalizations.
-/

noncomputable section
open Filter Real

namespace HaefligerThurston.Bootstrap

/-- Explicit feasibility with the choices D = B+C+2N+20 and κ > 20(1+d).
Any extra finite order requirement can be included in rMin. -/
theorem feasible_parameters {κ B C N F A d εmax : ℝ} (s rMin : ℕ)
    (Cnn : 0 ≤ C) (Nnn : 0 ≤ N) (Fge : 1 ≤ F) (Ann : 0 ≤ A)
    (dnn : 0 ≤ d) (εpos : 0 < εmax)
    (κbig : 20*(1+d) < κ) (Bbig : 100*(1+C+N) ≤ B) :
    ∃ p : Parameters, p.κ = κ ∧ p.B = B ∧ p.C = C ∧ p.N = N ∧ p.F = F ∧
      p.A = A ∧ p.d = d ∧ p.s = s ∧ p.D = B+C+2*N+20 ∧ p.ε ≤ εmax ∧ rMin ≤ p.r₀ := by
  let D := B+C+2*N+20
  let ε := min εmax ((κ-d)/(2*(A+1)))
  have den : 0 < 2*(A+1) := by linarith
  have epos : 0 < ε := lt_min εpos (div_pos (by linarith) den)
  have width : d + A*(ε+ε) ≤ κ := by
    have h : ε * (2*(A+1)) ≤ κ-d := (le_div_iff₀ den).mp (min_le_right _ _)
    linarith
  have bpos : 0 < B := by linarith
  have margin : C+2+(2*D+1) < B*κ := by
    unfold D
    linarith [mul_lt_mul_of_pos_left (by linarith : 20 < κ) bpos]
  have grows : Tendsto (fun r : ℕ => (↑(r-s) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_sub_atTop_nat s)
  have choice := (eventually_ge_atTop rMin).and
    ((eventually_ge_atTop (2*s+3)).and
      ((grows.const_div_atTop D).eventually_le_const (show 0 < ε/2 by linarith)))
  obtain ⟨r,hr,order,radius⟩ := choice.exists
  let p : Parameters := {
    κ := κ, B := B, C := C, D := D, N := N, F := F, ε := ε, A := A,
    d := d, s := s, r₀ := r, grow := by linarith
    Bpos := bpos, Cnn := Cnn, Nnn := Nnn, Fge := Fge, εpos := epos,
    Ann := Ann, dnn := dnn, dlt := by linarith
    rawMargin := by unfold D; linarith
    highMargin := margin, widthMargin := width, orderLarge := by omega
    radiusMargin := radius }
  exact ⟨p, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, min_le_left _ _, hr⟩

/-- After choosing r₀, finitely many constants can be paid by making T₀ large.
The separate geometric requirement on the order-one input is outside this
statement. -/
theorem feasible_seed {α : Type*} (p : Parameters) (s : Stage α) (c : ℕ → ℝ)
    (nn : ∀ r, 0 ≤ c r) :
    ∀ᶠ T : ℝ in atTop, ∀ cap : ℕ, p.r₀ ≤ cap →
      ∃ a : Seed p α, a.start = s ∧ a.T₀ = T ∧ a.c = c ∧ a.cap₀ = cap := by
  have time : Tendsto (fun T : ℝ => T) atTop atTop := tendsto_id
  filter_upwards [eventually_ge_atTop (2 : ℝ),
    (time.const_mul_atTop p.εpos).eventually_ge_atTop 1,
    (time.const_mul_atTop (by linarith [p.εpos] : 0 < p.ε/2)).eventually_ge_atTop p.cost,
    eventually_ge_atTop ((p.r₀ : ℝ)*p.cost),
    (time.const_mul_atTop p.Bpos).eventually_ge_atTop (s.M p.r₀),
    eventually_ge_atTop (c p.r₀), eventually_ge_atTop s.w] with T a b e f g h l
  intro cap hc
  have ht : s.M p.r₀ ≤ exp (p.B*T) := g.trans (by linarith [add_one_le_exp (p.B*T)])
  have ct : c p.r₀ ≤ exp T := h.trans (by linarith [add_one_le_exp T])
  exact ⟨⟨s, T, c, cap, nn, a, b, e, f, hc, ht, ct, l⟩, rfl, rfl, rfl, rfl⟩

/-- A polynomial count in the old width and cutoff gives an additive
logarithmic estimate. Positive powers may first be rounded up to integers. -/
lemma log_count {m m' H C : ℝ} {d k : ℕ} (mnn : 0 ≤ m) (m'nn : 0 ≤ m')
    (Hge : 1 ≤ H) (Cnn : 0 ≤ C)
    (step : m' ≤ C * (1+m)^d * H^k) :
    log (2+m') ≤ log (2+C) + (d : ℝ) * log (2+m) + (k : ℝ)*log H := by
  have hp : 0 < H := by linarith
  have h1 : 1 ≤ (2+m)^d := one_le_pow₀ (by linarith)
  have h2 : 1 ≤ H^k := one_le_pow₀ Hge
  have h3 : C * (1+m)^d * H^k ≤ C * (2+m)^d * H^k := by
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by linarith) (by linarith) d) Cnn) (by positivity)
  have h : 2 + m' ≤ (2+C) * (2+m)^d * H^k := by
    linarith [one_le_mul_of_one_le_of_one_le h1 h2]
  have l := log_le_log (by positivity) h
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_pow, log_pow] at l
  exact l

/-- Apply this twice, for the local and global widths, and take their
maximum. The fixed coefficient A absorbs arbitrary counting constants. -/
lemma normalized_count {m m' H C W A w : ℝ} {d k : ℕ}
    (mnn : 0 ≤ m) (m'nn : 0 ≤ m') (Hge : 1 ≤ H) (Cnn : 0 ≤ C)
    (step : m' ≤ C * (1+m)^d * H^k) (Wpos : 0 < W)
    (scale : log (2+m)/W ≤ w) (constant : log (2+C)/W ≤ A) (power : (k : ℝ)/W ≤ A) :
    log (2+m')/W ≤ (d : ℝ)*w + A*(1+log H) := by
  refine (div_le_div_of_nonneg_right (log_count mnn m'nn Hge Cnn step) Wpos.le).trans ?_
  rw [add_div, add_div, mul_div_assoc, ← div_mul_eq_mul_div]
  linarith [mul_le_mul_of_nonneg_left scale (Nat.cast_nonneg d),
    mul_le_mul_of_nonneg_right power (log_nonneg Hge)]

end HaefligerThurston.Bootstrap
