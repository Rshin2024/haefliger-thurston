import PrefixLength
import AnyEvalRows
/-!
# A single stage threshold and a depth linear in i+1

The threshold uses only the low gauge order and Sobolev core. The
constants for all higher derivative orders are selected simultaneously.
-/
noncomputable section
namespace HaefligerThurston.DimPrefix

variable {dim : ℕ}

open Hopf.Rewrite Summation Rapid Tame Factor.Concrete MeasureTheory Post.Dimension
open HaefligerThurston.Prefix

variable (B : Book) (m : ℕ)

def depth := max (4 * Rows.mass B m 0) (Rows.ratio B)

lemma count (i : ℕ) : 4 * Rows.length B m i + 1 ≤ 2^(depth B m * (i+1)) := by
  have h := (Rows.linear_mass B m i).trans (Rows.mass_estimate B m i)
  have p : 4 * Rows.mass B m 0 ≤ 2^depth B m :=
    (le_max_left _ _).trans (Nat.lt_two_pow_self (n:=depth B m)).le
  have q : Rows.ratio B ≤ 2^depth B m :=
    (le_max_right _ _).trans (Nat.lt_two_pow_self (n:=depth B m)).le
  rw [pow_mul,pow_succ']
  apply le_trans _ (Nat.mul_le_mul p (Nat.pow_le_pow_left q i))
  rw [Nat.mul_assoc]
  omega

variable {μ : Measure (HaefligerThurston.DimSpace dim)} (c : Calculus μ) (d L : ℕ) (H : ℝ)

def lowFee := (2:ℝ)^d * wordCost (L-1)
def upper (n : ℕ) := (2*c.K n)^(d+1)
def threshold := max (lowFee d L) (c.W * upper c d (core (Fin (dim+2))) * H)

lemma lowFee_ge : 1 ≤ lowFee d L :=
  one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (wordCost_ge _)

lemma upper_ge (n : ℕ) : 1 ≤ upper c d n :=
  one_le_pow₀ (one_le_mul_of_one_le_of_one_le (by norm_num) (c.hK _))

lemma threshold_ge : 1 ≤ threshold c d L H :=
  (lowFee_ge d L).trans (le_max_left ..)

lemma upper_bound (n i : ℕ) : mult c n (d*(i+1)) ≤ upper c d n ^ (i+1) := by
  rw [mult,upper,←pow_mul]
  apply pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le (by norm_num) (c.hK _))
  rw [Nat.succ_mul];omega

variable {d L H} {i k : ℕ} {σ : ℝ}

lemma time_le (hs : 0 < σ) (ht : σ * threshold c d L H ^ (i+1) ≤ 1) : σ ≤ 1 :=
  (le_mul_of_one_le_right hs.le (one_le_pow₀ (threshold_ge ..))).trans ht

lemma low_clock (hk : k+1 ≤ 2^(d*(i+1))) (hs : 0 < σ)
    (ht : σ * threshold c d L H ^ (i+1) ≤ 1) :
    (k+1:ℝ)*wordCost (L-1)*σ ≤ 1 := by
  have e : (k:ℝ)+1 ≤ (2:ℝ)^(d*(i+1)) := by exact_mod_cast hk
  have w := wordCost_ge (L-1)
  rw [mul_comm _ σ]
  apply le_trans _ ht
  apply mul_le_mul_of_nonneg_left _ hs.le
  apply le_trans _ (pow_le_pow_left₀ (zero_le_one.trans (lowFee_ge d L)) (le_max_left _ _) _)
  rw [lowFee,mul_pow,←pow_mul]
  exact mul_le_mul e (le_self_pow₀ w (by omega)) (zero_le_one.trans w) (by positivity)

lemma high_clock (hH : 1 ≤ H) (hs : 0 < σ)
    (ht : σ * threshold c d L H ^ (i+1) ≤ 1) :
    c.W * (mult c (core (Fin (dim+2))) (d*(i+1)) * (H*σ^24)) ≤ 1 := by
  have hw := c.hW
  have hu := upper_ge c d (core (Fin (dim+2)))
  have he : c.W * mult c (core (Fin (dim+2))) (d*(i+1)) * H ≤ threshold c d L H ^ (i+1) := by
    apply le_trans _ (pow_le_pow_left₀ (by positivity : 0 ≤ c.W * upper c d (core (Fin (dim+2))) * H)
      (le_max_right _ _) _)
    rw [mul_pow,mul_pow]
    exact mul_le_mul (mul_le_mul (le_self_pow₀ hw (by omega)) (upper_bound c d _ i)
      (mult_nn ..) (by positivity)) (le_self_pow₀ hH (by omega)) (by positivity) (by positivity)
  have hσ : σ^24 ≤ σ := by
    simpa using pow_le_pow_of_le_one hs.le (time_le c hs ht) (by decide : 1 ≤ 24)
  rw [←mul_assoc,←mul_assoc,mul_comm _ (σ^24)]
  exact (mul_le_mul hσ he
    (mul_nonneg (mul_nonneg (zero_le_one.trans hw) (mult_nn ..)) (zero_le_one.trans hH)) hs.le).trans ht

end HaefligerThurston.DimPrefix
