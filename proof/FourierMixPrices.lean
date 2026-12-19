import FourierMixCollect
import PrefixConjugationResult
/-!
# Uniform room for one collection of conjugates

The advance in level depends only on dimension and precision. The
required nominal-to-effective radius ratio is a separate explicit number.
-/
noncomputable section
namespace HaefligerThurston.Fourier.Tower.Mix
open Smooth Prefix Prefix.Graded Prefix.Torus AffinePlot.Sheets

variable {ι : Type} [Fintype ι] [DecidableEq ι] {H : Radius} {n k j K : ℕ}
  {s : Schedule ι H n}

def factor (ι : Type) [Fintype ι] := 4*Real.sqrt (Fintype.card ι)*2

def room (ι : Type) [Fintype ι] (n k : ℕ) := factor ι * (((n+2:ℕ):ℝ)^k)

omit [DecidableEq ι] in
lemma room_ge [Nonempty ι] (n k : ℕ) : 1 ≤ room ι n k := by
  have hd : (1:ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hr := Real.sqrt_le_sqrt hd
  rw [Real.sqrt_one] at hr
  exact one_le_mul_of_one_le_of_one_le (by unfold factor;linarith)
    (one_le_pow₀ (by exact_mod_cast (show 1≤n+2 by omega)))

lemma move_cost (ι : Type) [Fintype ι] [DecidableEq ι] (n : ℕ) :
    Cost (Taylor.params ι n) (fun p => conjugateCost ι p.H p.R 2 (n+2)) := by
  let s := Taylor.params ι n
  have a := Cost.allowance s
  have b := Cost.const s (by norm_num : (0:ℝ)≤2)
  have d := Cost.const s (Nat.cast_nonneg (n+2))
  have c := Cost.const s (Nat.cast_nonneg (Fintype.card ι))
  have h := ((Cost.radius s).nominal (n+2)).loss.mul a
  exact ((b.mul h).add (b.mul (a.add (b.mul (d.mul h))))).add (b.mul (d.mul (c.mul h)))

def turn (ι : Type) [Fintype ι] [DecidableEq ι] (n : ℕ) :=
  (move_cost ι n).bound.choose + ⌈factor ι⌉₊

def seed (ι : Type) [Fintype ι] [DecidableEq ι] (n : ℕ) :=
  (uniform_start ι n).choose

def run (ι : Type) [Fintype ι] [DecidableEq ι] (n k K : ℕ) := k+turn ι n+K

def next (ι : Type) [Fintype ι] [DecidableEq ι] (n k K : ℕ) :=
  run ι n k K+1+seed ι n+1

lemma growth (s : Schedule ι H n) (k j : ℕ) :
    (s.bound k)^j ≤ s.bound (k+j) := by
  rw [Schedule.bound,Schedule.bound,pow_add,pow_mul]
  exact pow_le_pow_right₀ (by change 1 ≤ s.bound k;linarith [s.big k])
    (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (Center.exponent_large s) _))

lemma toll (s : Schedule ι H n) (k : ℕ) :
    conjugateCost ι H.val (s.bound k) 2 (n+2) ≤ s.bound (k+turn ι n) := by
  let p : Taylor.Window ι n := ⟨_,_,_,_,s.range k⟩
  exact ((move_cost ι n).bound.choose_spec p).trans
    ((growth s k _).trans (s.bound_mono (by unfold turn;omega)))

lemma charge (s : Schedule ι H n) (k : ℕ) :
    newCost ι H.val (s.bound k) 2 (n+2) ≤ s.bound (k+turn ι n) := by
  have hu := overhead_nn ι (zero_le_one.trans H.property) (s.nn k) (n+2)
  have hr := s.nn k
  apply le_trans _ (toll s k)
  unfold conjugateCost
  exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))

lemma spread (s : Schedule ι H n) (k : ℕ) (h : room ι n k*s.h ≤ H.val) :
    enlarged ι 2 (s.rad k) ≤ s.rad (k+turn ι n) := by
  have h₀ : 0 ≤ factor ι := by unfold factor;positivity
  have h₁ : factor ι ≤ (((n+2:ℕ):ℝ)^turn ι n) := by
    apply (Nat.le_ceil _).trans
    exact_mod_cast (Nat.le_add_left _ _).trans (Nat.lt_two_pow_self.le.trans
      (Nat.pow_le_pow_left (show 2 ≤ n+2 by omega) _))
  have u := zero_le_one.trans s.limits.inner
  change factor ι * s.rad k ≤ _
  apply (mul_le_mul_of_nonneg_left (min_le_right _ _) h₀).trans
  rw [←mul_assoc,Schedule.rad,add_comm k,pow_add]
  exact le_min h (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h₁ (by positivity)) u)

lemma origin_le (ι : Type) [Fintype ι] [DecidableEq ι] (n k K : ℕ) : k ≤ next ι n k K := by
  unfold next run;omega

end HaefligerThurston.Fourier.Tower.Mix
