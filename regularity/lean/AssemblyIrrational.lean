import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Quantitative irrational translations for address changes

We use the particular step ξ = √2 − 1. All losses in the integer
range are polynomial. The proof includes the sign choice when
Dirichlet approximation gives a negative residual.
-/

namespace HaefligerThurston.Assembly.Address
noncomputable section
open Real

lemma root : (1 : ℝ) < √2 ∧ √2 < 2 := by
  have a := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have b := Real.sqrt_nonneg 2
  constructor <;> nlinarith

lemma int_gap (m : ℤ) (h : m ≠ 0) : (1 : ℝ) ≤ |(m : ℝ)| := by
  exact_mod_cast Int.one_le_abs h

/-- A uniform lower bound for every nonzero integer multiple in range. -/
theorem gap {n : ℕ} (m j : ℤ) (hm : m ≠ 0) (hn : |(m : ℝ)| ≤ n) :
    1 / (5 * (n : ℝ)) ≤ |(m : ℝ)*√2 - (j : ℝ)| := by
  let x := (m : ℝ)*√2
  let y := (j : ℝ)
  have a := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have u : x - y ≠ 0 := sub_ne_zero.mpr ((irrational_sqrt_two.intCast_mul hm).ne_int j)
  have v : x + y ≠ 0 := by
    have e := (irrational_sqrt_two.intCast_mul hm).ne_int (-j)
    rw [Int.cast_neg] at e
    rw [← sub_neg_eq_add]
    exact sub_ne_zero.mpr e
  have e : (x-y)*(x+y) = ((2*m^2-j^2 : ℤ) : ℝ) := by
    dsimp [x,y]
    push_cast
    nlinarith [congrArg (fun v : ℝ => (m : ℝ)^2*v) a]
  have b : 2*m^2-j^2 ≠ (0 : ℤ) := by
    intro h
    rw [h,Int.cast_zero] at e
    exact mul_ne_zero u v e
  have low := int_gap _ b
  rw [← e,abs_mul] at low
  have n1 := (int_gap m hm).trans hn
  have pos : (0 : ℝ) < 5*n := by linarith
  change _ ≤ |x-y|
  by_cases far : 1 ≤ |x-y|
  · exact le_trans ((div_le_iff₀ pos).mpr (by linarith)) far
  have hx : |x| ≤ 2*n := by
    rw [show x = _ from rfl,abs_mul,abs_of_pos (by positivity : 0 < √2)]
    nlinarith [mul_le_mul_of_nonneg_left root.2.le (abs_nonneg (m : ℝ))]
  have hy : |x+y| ≤ 5*n := by
    rw [show x+y = x+x-(x-y) by ring]
    exact (abs_sub _ _).trans (by linarith [abs_add_le x x])
  exact (div_le_iff₀ pos).mpr (low.trans (mul_le_mul_of_nonneg_left hy (abs_nonneg _)))

lemma hit {n : ℕ} {δ : ℝ} (hn : 0 < n)
    (a : 1 / (5 * (n : ℝ)) ≤ δ) (b : δ ≤ 1 / ((n : ℝ)+1))
    {l r : ℝ} (hl : 0 < l) (hr : r < 1) (wide : 1 / ((n : ℝ)+1) < r-l) :
    ∃ k : ℕ, 0 < k ∧ k ≤ 5*n ∧ l ≤ k*δ ∧ k*δ < r := by
  have d : 0 < δ := lt_of_lt_of_le (by positivity) a
  let k := ⌈l/δ⌉₊
  have u : l ≤ k*δ := (div_le_iff₀ d).mp (Nat.le_ceil _)
  have v : (k : ℝ)*δ < r := by
    have e := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (div_pos hl d).le) d
    rw [add_mul,div_mul_cancel₀ _ d.ne',one_mul] at e
    exact e.trans (by linarith)
  have m := mul_le_mul_of_nonneg_left a (Nat.cast_nonneg k)
  have q : (k : ℝ) ≤ 5*n := by
    rw [← div_le_one (by positivity : (0 : ℝ) < 5*n)]
    rw [← mul_one_div]
    exact m.trans (v.le.trans hr.le)
  exact ⟨k,Nat.ceil_pos.mpr (div_pos hl d),by exact_mod_cast q,u,v⟩

/-- Reach a prescribed interval by at most 5 n² steps of the
irrational translation, taken modulo one. -/
theorem net {n : ℕ} (hn : 0 < n) {l r : ℝ}
    (hl : 0 < l) (hr : r < 1) (wide : 1 / ((n : ℝ)+1) < r-l) :
    ∃ m : ℕ, 0 < m ∧ m ≤ 5*n*n ∧
      l ≤ Int.fract ((m : ℝ)*√2) ∧ Int.fract ((m : ℝ)*√2) ≤ r := by
  obtain ⟨t,ht,htn,b⟩ := Real.exists_nat_abs_mul_sub_round_le (√2) hn
  let j := round ((t : ℝ)*√2)
  let e := (t : ℝ)*√2 - (j : ℝ)
  have a : 1 / (5 * (n : ℝ)) ≤ |e| := by
    have g := gap (n := n) (t : ℤ) j (by omega) (by
      rw [Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg t)]
      exact_mod_cast htn)
    rw [Int.cast_natCast] at g
    exact g
  by_cases he : 0 ≤ e
  · obtain ⟨k,hk,kn,u,v⟩ := hit hn a b hl hr wide
    rw [abs_of_nonneg he] at u v
    refine ⟨k*t,Nat.mul_pos hk ht,Nat.mul_le_mul kn htn,?_⟩
    have eq : Int.fract (((k*t : ℕ) : ℝ)*√2) = k*e := by
      rw [← Int.fract_sub_intCast _ ((k : ℤ)*j)]
      rw [show ((k*t : ℕ) : ℝ)*√2 - (((k : ℤ)*j : ℤ) : ℝ) = k*e by
        unfold e; push_cast; ring]
      exact Int.fract_eq_self.mpr ⟨hl.le.trans u,v.trans hr⟩
    rw [eq]
    exact ⟨u,v.le⟩
  · obtain ⟨k,hk,kn,u,v⟩ := hit hn a b (l := 1-r) (r := 1-l)
      (by linarith) (by linarith) (by linarith)
    rw [abs_of_neg (lt_of_not_ge he)] at u v
    refine ⟨k*t,Nat.mul_pos hk ht,Nat.mul_le_mul kn htn,?_⟩
    have eq : Int.fract (((k*t : ℕ) : ℝ)*√2) = 1 + k*e := by
      rw [← Int.fract_sub_intCast _ ((k : ℤ)*j-1)]
      rw [show ((k*t : ℕ) : ℝ)*√2 - (((k : ℤ)*j-1 : ℤ) : ℝ) = 1 + k*e by
        unfold e; push_cast; ring]
      exact Int.fract_eq_self.mpr ⟨by linarith,by linarith⟩
    rw [eq]
    constructor <;> linarith

end
end HaefligerThurston.Assembly.Address
