import AnyActions

/-! The same exponent of the small parameter is used for every high
order. The base of the exponential in i may depend on the order. -/
noncomputable section
namespace HaefligerThurston.Dimension

variable {dim : ℕ}

open HaefligerThurston.Summation HaefligerThurston.Hopf.Rewrite
open HaefligerThurston.Rapid HaefligerThurston.Tame HaefligerThurston.RowRate
open HaefligerThurston.Post MeasureTheory Metric
open HaefligerThurston
open scoped ContDiff


def bill (i : ℕ) (x : ℝ) (p : ℕ) (H c : ℝ) := c^(i+1) * x⁻¹^p * H

variable {x H c d a v : ℝ} {i p q : ℕ}

structure Price (i : ℕ) (x H : ℝ) : Prop where
  pos : 0 < x
  cap : x ≤ 1
  lower : 1 ≤ H

namespace Price
variable (r : Price i x H)
include r

lemma ge (hc : 1 ≤ c) (p : ℕ) : 1 ≤ bill i x p H c :=
  one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ hc) (one_le_pow₀ ((one_le_inv₀ r.pos).mpr r.cap))) r.lower

lemma mono (hc : 1 ≤ c) (hd : c ≤ d) (e : p ≤ q) :
    bill i x p H c ≤ bill i x q H d := by
  have h := (one_le_inv₀ r.pos).mpr r.cap
  have hs := r.lower
  unfold bill
  exact mul_le_mul_of_nonneg_right (mul_le_mul
    (pow_le_pow_left₀ (zero_le_one.trans hc) hd _)
    (pow_le_pow_right₀ h e) (pow_nonneg (by linarith) _)
    (pow_nonneg (zero_le_one.trans (hc.trans hd)) _)) (by linarith)

lemma prod (hc : 1 ≤ c) (_hd : 1 ≤ d)
    (ha : 0 ≤ a) (u : a ≤ d^(i+1)) (k : v ≤ bill i x p H c) :
    a * v ≤ bill i x p H (d*c) := by
  have h := zero_le_one.trans (r.ge hc p)
  apply (mul_le_mul_of_nonneg_left k ha).trans
  exact (mul_le_mul_of_nonneg_right u h).trans_eq (by unfold bill;rw [mul_pow];ring)

lemma scale (hc : 1 ≤ c) (hd : 1 ≤ d) (k : v ≤ bill i x p H c) :
    d * v ≤ bill i x p H (d*c) :=
  r.prod hc hd (zero_le_one.trans hd) (le_self_pow₀ hd (by omega)) k

lemma plus (hc : 1 ≤ c) (k : v ≤ bill i x p H c) :
    1 + v ≤ bill i x p H (2*c) :=
  (show 1 + v ≤ 2*bill i x p H c by linarith [r.ge hc p]).trans
    (r.scale hc (by norm_num) le_rfl)

lemma lose (_hc : 1 ≤ c) (k : v ≤ bill i x p H c) (n m : ℕ) :
    v / (x^n)^m ≤ bill i x (p+n*m) H c := by
  have h := r.pos
  apply (div_le_div_of_nonneg_right k (by positivity : 0 ≤ (x^n)^m)).trans
  exact le_of_eq (by unfold bill;rw [div_eq_mul_inv,←pow_mul,pow_add,←inv_pow];ring)

lemma base (hc : 1 ≤ c) (hd : 1 ≤ d) (p : ℕ) :
    d^(i+1)*x⁻¹^p*(1+c^(i+1)*H) ≤ bill i x p H (d*(2*c)) := by
  have h := r.pos
  have e : 1 + c^(i+1)*H ≤ bill i x 0 H (2*c) :=
    r.plus hc (by simp [bill])
  apply (mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ d^(i+1)*x⁻¹^p)).trans
  exact le_of_eq (by unfold bill;rw [mul_pow,pow_zero];ring)

end Price
end HaefligerThurston.Dimension
