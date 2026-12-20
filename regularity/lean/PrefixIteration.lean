import PrefixCorrector
/-!
# Finite inversion estimates for the projected correction

One iterate gains one factor of t. Stability under changing the actual
input is proved separately and does not require a common witness.
-/
noncomputable section
namespace HaefligerThurston.Prefix.Torus
open MeasureTheory Smooth Phase Finset
open scoped Topology ContDiff RealInnerProductSpace ComplexConjugate
variable {ι : Type} [Fintype ι] [DecidableEq ι] {L t M δ ε R : ℝ} {N : ℕ}
  {F G g h : Field ι}

def price (ι : Type) [Fintype ι] (L M R : ℝ) (N : ℕ) :=
  (speed ι L M)^N * radius ι L M + 2 * loss ι L * R

namespace Regime
variable (u : Regime ι L M t)
include u

omit [DecidableEq ι] in
lemma price_nn (hR : 0 ≤ R) (N : ℕ) : 0 ≤ price ι L M R N :=
  add_nonneg (mul_nonneg (pow_nonneg u.speed_nn N) u.radius_nn)
    (mul_nonneg (mul_nonneg (by norm_num) u.loss_nn) hR)

omit [DecidableEq ι] in
lemma small_radius (h : Small (t*M) F) : Small (t*radius ι L M) F :=
  h.mono (mul_le_mul_of_nonneg_left u.radius_le u.ht.le)

lemma solve_small (hg : Chart g) (ha : Near (t*M) g id) (n : ℕ) :
    Small (t*radius ι L M) (solve L g n) := by
  have h0 : Small (t*radius ι L M) (0:Field ι) := by
    intro x;rw [Pi.zero_apply,norm_zero];exact mul_nonneg u.ht.le u.radius_nn
  have hl := zero_le_one.trans u.hl
  induction n with
  | zero => exact h0
  | succ n ih =>
    have hh : Near (t*radius ι L M) (solve L g n) 0 := by
      intro x;rw [Pi.zero_apply,sub_zero];exact ih x
    have e := u.stable (solve_cube hl g n) (Cube.zero ι L) hg (Chart.identity ι) ih h0 hh ha
    rw [step_id hl] at e
    intro x
    have h := e x
    rw [Pi.zero_apply,sub_zero] at h
    rw [solve,Function.iterate_succ_apply']
    exact h.trans_eq (by unfold radius;ring)

lemma solve_near (hg : Chart g) (hh : Chart h)
    (ha : Near (t*M) g id) (hb : Near (t*M) h id) (he : Near ε g h) (n : ℕ) :
    Near (2*loss ι L*ε) (solve L g n) (solve L h n) := by
  have hl := zero_le_one.trans u.hl
  induction n with
  | zero =>
    intro x
    rw [solve,solve,Function.iterate_zero_apply,Function.iterate_zero_apply,sub_self,norm_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) u.loss_nn) he.nn
  | succ n ih =>
    have e := u.stable (solve_cube hl g n) (solve_cube hl h n) hg hh
      (u.solve_small hg ha n) (u.solve_small hh hb n) ih he
    rw [solve,solve,Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact e.mono (by exact le_of_eq (by ring))

omit [DecidableEq ι] in
lemma advance (n : ℕ) (he : 0 ≤ ε) :
    t * speed ι L M / 2 * ((t * speed ι L M)^n * (t*radius ι L M) + 2*loss ι L*ε) +
      loss ι L*ε ≤
    (t * speed ι L M)^(n+1) * (t*radius ι L M) + 2*loss ι L*ε := by
  have hz := mul_nonneg u.ht.le u.speed_nn
  have hu := mul_nonneg u.ht.le u.radius_nn
  have hε := mul_nonneg u.loss_nn he
  have h₀ := mul_nonneg hz (mul_nonneg (pow_nonneg hz n) hu)
  have h₁ := mul_le_mul_of_nonneg_right u.time hε
  rw [pow_succ]
  linarith

lemma iterate (hg : Chart g) (ha : Near (t*M) g id)
    (hf : Cube L F) (hb : Small (t*M) F) (he : Near ε g (omega F)) (n : ℕ) :
    Near ((t * speed ι L M)^n * (t*radius ι L M) + 2*loss ι L*ε)
      (solve L g n) F := by
  have hl := zero_le_one.trans u.hl
  have hu := u.small_radius hb
  induction n with
  | zero =>
    intro x
    rw [solve,Function.iterate_zero_apply,Pi.zero_apply,zero_sub,norm_neg,pow_zero,one_mul]
    exact (hu x).trans (le_add_of_nonneg_right (mul_nonneg
      (mul_nonneg (by norm_num) u.loss_nn) he.nn))
  | succ n ih =>
    have e := u.contract (solve_cube hl g n) hf hg hf.toRegular.chart
      (u.solve_small hg ha n) hu ih he
    rw [step_fix hl hf] at e
    rw [solve,Function.iterate_succ_apply']
    exact e.mono (u.advance n he.nn)

theorem field_error (hg : Chart g) (ha : Near (t*M) g id)
    (hf : Cube L F) (hb : Small (t*M) F) (he : Near (t^N*R) g (omega F)) :
    Near (t^N*price ι L M R N) (solve L g N) F := by
  apply (u.iterate hg ha hf hb he N).mono
  have hr := mul_le_of_le_one_left u.radius_nn u.hu
  apply (add_le_add_left (mul_le_mul_of_nonneg_left hr (pow_nonneg
    (mul_nonneg u.ht.le u.speed_nn) N)) _).trans
  rw [mul_pow,price]
  exact le_of_eq (by ring)

theorem map_error (hg : Chart g) (ha : Near (t*M) g id)
    (hf : Cube L F) (hb : Small (t*M) F) (he : Near (t^N*R) g (omega F)) :
    Near (t^N*(R + 2*price ι L M R N)) g (omega (solve L g N)) := by
  have e := u.field_error hg ha hf hb he
  have hh := ((solve_cube (zero_le_one.trans u.hl) g N).toRegular.stable_one
    hf.toRegular ((hf.lip u.hl (u.small_radius hb)).mono u.half) e).symm
  exact (he.trans hh).mono (le_of_eq (by ring))

end Regime
end HaefligerThurston.Prefix.Torus
