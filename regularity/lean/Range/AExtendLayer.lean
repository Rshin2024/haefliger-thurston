import Range.AData
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Linarith

/-! Interpolation of functions of a finite address prefix on the whole spatial slots. -/

noncomputable section
namespace HTRange.A
open FiniteTransport Metric
open scoped ContDiff

variable {p n d B k : ℕ} {g : Grid p n d B} {H : ℝ}

namespace Layer

def profile (n : ℕ) : ContDiffBump (0 : E n) :=
  ⟨3, 4, by norm_num, by norm_num⟩

def window (c : E n) (R : ℝ) (z : E n) : ℝ := profile n (R⁻¹ • (z-c))

lemma window_smooth (c : E n) (R : ℝ) (r : ℕ) : ContDiff ℝ r (window c R) :=
  ((profile n).contDiff (n := r)).comp ((contDiff_id.sub contDiff_const).const_smul R⁻¹)

lemma window_norm (c z : E n) {R : ℝ} (hR : 0 < R) :
    ‖R⁻¹ • (z-c)‖ = dist z c / R := by
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le), ← dist_eq_norm, div_eq_inv_mul]

lemma window_one {c z : E n} {R : ℝ} (hR : 0 < R) (h : dist z c ≤ 2 * R) :
    window c R z = 1 := by
  apply (profile n).one_of_mem_closedBall
  rw [mem_closedBall, dist_zero_right, window_norm c z hR]
  change dist z c / R ≤ 3
  rw [div_le_iff₀ hR]
  linarith

lemma window_zero {c z : E n} {R : ℝ} (hR : 0 < R) (h : dist z c > 4 * R) :
    window c R z = 0 := by
  apply (profile n).zero_of_le_dist
  rw [dist_zero_right, window_norm c z hR]
  change 4 ≤ dist z c / R
  exact (le_div_iff₀ hR).mpr h.le

variable (L : Layer g H k)

lemma radius_pos (i : Addr p) (hi : i ∈ L.reps) : 0 < L.R i :=
  (pow_pos g.pos _).trans_le (L.scale i hi)

lemma other_far {i j : Addr p} (hi : i ∈ L.reps) (hj : j ∈ L.reps) (hne : j ≠ i)
    {z : E n} (hz : dist z (g.center i) ≤ 4 * L.R i) :
    4 * L.R j < dist z (g.center j) := by
  have h := (L.sep i hi j hj hne.symm).trans_le (dist_triangle _ z _)
  rw [dist_comm (g.center i) z] at h
  linarith

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

def term (f : Addr p → V) (i : Addr p) (z : E n) : V :=
  window (g.center i) (L.R i) z • f i

def interp (f : Addr p → V) (z : E n) : V := ∑ i ∈ L.reps, L.term f i z

lemma term_smooth (f : Addr p → V) (i : Addr p) (r : ℕ) : ContDiff ℝ r (L.term f i) :=
  (window_smooth (g.center i) (L.R i) r).smul_const (f i)

lemma interp_smooth (f : Addr p → V) (r : ℕ) : ContDiff ℝ r (L.interp f) :=
  ContDiff.sum (fun i _ => L.term_smooth f i r)

lemma interp_slot {j : ℕ} (hj : j + 3 ≤ k) (f : Addr p → V)
    (hf : ∀ a b, Legal B a → Legal B b → Near B j a b → f a = f b)
    (a : Addr p) (ha : Legal B a) (z : E n) (hz : z ∈ g.slot a) :
    L.interp f z = f a := by
  have hi := L.mem a ha
  have hp := L.radius_pos _ hi
  have hc : dist z (g.center (L.rep a)) ≤ 2 * L.R (L.rep a) := by
    have hb : dist z (g.center a) ≤ g.rad a := mem_closedBall.mp hz
    exact (dist_triangle z (g.center a) _).trans
      ((add_le_add_left hb _).trans (by rw [add_comm]; exact L.fit a ha))
  unfold interp
  rw [Finset.sum_eq_single_of_mem _ hi]
  · rw [term, window_one hp hc, one_smul]
    exact (hf a _ ha (L.legal _ hi) (L.nearby a ha j hj)).symm
  · intro b hb hne
    have h := L.other_far hi hb hne (z := z) (by linarith)
    rw [term, window_zero (L.radius_pos _ hb) h, zero_smul]

end Layer

/-- At a fixed level, equality on prefixes suffices without any bound on the values. -/
theorem extend_finite {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (lay : ∀ j, Nonempty (Layer g H j)) (f : Addr p → V)
    (hf : ∀ a b, Legal B a → Legal B b → Near B k a b → f a = f b) :
    ∃ U : E n → V, ContDiff ℝ (d+1) U ∧ ∀ a, Legal B a → ∀ z ∈ g.slot a, U z = f a := by
  obtain ⟨L⟩ := lay (k+3)
  refine ⟨L.interp f, ?_, L.interp_slot le_rfl f hf⟩
  simpa only [Nat.cast_succ] using L.interp_smooth f (d+1)

theorem extend (lay : ∀ j, Nonempty (Layer g H j)) (f : Addr p → E n)
    (hf : ∀ a b, Legal B a → Legal B b → Near B k a b → f a = f b)
    (_hw : ∃ W : ℝ, ∀ a, Legal B a → ‖f a‖ ≤ W) :
    ∃ U : E n → E n, ContDiff ℝ (d+1) U ∧ ∀ a, Legal B a → ∀ z ∈ g.slot a, U z = f a :=
  extend_finite lay f hf

theorem extend_scalar (lay : ∀ j, Nonempty (Layer g H j)) (f : Addr p → ℝ)
    (hf : ∀ a b, Legal B a → Legal B b → Near B k a b → f a = f b)
    (_hw : ∃ W : ℝ, ∀ a, Legal B a → ‖f a‖ ≤ W) :
    ∃ U : E n → ℝ, ContDiff ℝ (d+1) U ∧ ∀ a, Legal B a → ∀ z ∈ g.slot a, U z = f a :=
  extend_finite lay f hf

end HTRange.A
