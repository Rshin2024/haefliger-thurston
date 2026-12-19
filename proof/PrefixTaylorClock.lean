import PrefixTaylorCompare
/-!
# Polynomial costs of the projected logarithm

All choices of exponents occur before specializing to any admissible
window. The cost proof involves only finite sums, products and powers.
-/
noncomputable section
namespace HaefligerThurston.Prefix.Graded

open Smooth Torus

namespace Cost
variable {P ι : Type} [Fintype ι] {N : ℕ} {s : Parameters P ι N} {L : P → ℝ}

lemma nominal (h : Cost s L) (m : ℕ) : Cost s (fun p => Torus.nominal (L p) m) :=
  (const s (Nat.cast_nonneg (m-1))).mul h

lemma loss (h : Cost s L) : Cost s (fun p => Torus.loss ι (L p)) := by
  have d := const s (Nat.cast_nonneg (Fintype.card ι))
  have a := d.mul (((const s (by norm_num : (0:ℝ) ≤ 3)).mul h).pow (Fintype.card ι))
  have b := (const s (by positivity : 0 ≤ 2*Real.pi)).mul (d.mul h)
  exact (const s zero_le_one).add (a.mul ((const s zero_le_one).add b))

lemma work (s : Parameters P ι N) :
    Cost s (fun p => Torus.work ι (s.H p) (s.R p) N) :=
  ((((radius s).nominal N).loss.mul (const s (Nat.cast_nonneg N))).mul
    (allowance s)).add (allowance s)

end Cost

namespace Taylor

structure Window (ι : Type) (n : ℕ) where
  t : ℝ
  H : ℝ
  h : ℝ
  R : ℝ
  range : Range t H h R

variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ} (p : Window ι n)

def params (ι : Type) [Fintype ι] (n : ℕ) : Parameters (Window ι n) ι (n+2) :=
  scales ι n Window.t Window.H Window.h Window.R (fun _ => Set.univ) Window.range

def b (ι : Type) [Fintype ι] [DecidableEq ι] (n : ℕ) := (uniform_start ι n).choose
def r (ι : Type) [Fintype ι] [DecidableEq ι] (n : ℕ) := (uniform_tail ι n).choose

namespace Window

def L := nominal p.H (n+2)
def D := nominal p.L (n+2)
def M := work ι p.H p.R (n+2)
def A := 2 + p.L + p.M
def Q := p.A ^ b ι n
def B := p.M + loss ι p.D * ((n+2:ℕ):ℝ) * p.Q
def tail := (1+loss ι p.L) * (p.R + p.R ^ r ι n)
def gap := 2 * (p.Q + p.tail + p.R)
def toll := 6 * loss ι p.D * p.B
def pay := (p.gap + ((n+2:ℕ):ℝ)*p.R) + (p.R + 2*loss ι p.L*p.gap)
def pair := 2 * (p.Q + loss ι p.L*p.R + p.Q)
def budget := p.toll + p.pay + p.pair

omit [Fintype ι] [DecidableEq ι] in
lemma hH : 1 ≤ p.H := p.range.inner.trans p.range.outer
omit [Fintype ι] [DecidableEq ι] in
lemma hR : 0 ≤ p.R := by linarith [p.range.large]
omit [Fintype ι] [DecidableEq ι] in
lemma hL : 1 ≤ p.L := nom_one p.hH (by omega)
omit [Fintype ι] [DecidableEq ι] in
lemma hD : 1 ≤ p.D := nom_one p.hL (by omega)
omit [Fintype ι] [DecidableEq ι] in
lemma wider : p.L ≤ p.D := le_mul_of_one_le_left (zero_le_one.trans p.hL)
  (by exact_mod_cast (show 1 ≤ n+2-1 by omega))

omit [DecidableEq ι] in
lemma kL : 1 ≤ loss ι p.L := (basic ι (zero_le_one.trans p.hL)).1
omit [DecidableEq ι] in
lemma kD : 1 ≤ loss ι p.D := (basic ι (zero_le_one.trans p.hD)).1

omit [DecidableEq ι] in
lemma mR : p.R ≤ p.M :=
  le_add_of_nonneg_left (mul_nonneg (mul_nonneg (zero_le_one.trans p.kL)
    (Nat.cast_nonneg _)) p.hR)
omit [DecidableEq ι] in
lemma mpos : 0 ≤ p.M := p.hR.trans p.mR
omit [DecidableEq ι] in
lemma awide : p.M ≤ p.A := le_add_of_nonneg_left (by linarith [p.hL])
omit [DecidableEq ι] in
lemma arange : Range p.t p.L p.L p.A :=
  ⟨p.range.pos,p.range.unit,p.hL,le_rfl,by unfold A;linarith [p.mpos],
    by unfold A;linarith [p.hL,p.mpos]⟩

lemma qpos : 0 ≤ p.Q := pow_nonneg (p.mpos.trans p.awide) _
lemma bwide : p.M ≤ p.B := le_add_of_nonneg_right
  (mul_nonneg (mul_nonneg (zero_le_one.trans p.kD) (Nat.cast_nonneg _)) p.qpos)
lemma bpos : 0 ≤ p.B := p.mpos.trans p.bwide
lemma tail_nn : 0 ≤ p.tail :=
  mul_nonneg (by linarith [p.kL]) (add_nonneg p.hR (pow_nonneg p.hR _))
lemma gap_nn : 0 ≤ p.gap :=
  mul_nonneg (by norm_num) (add_nonneg (add_nonneg p.qpos p.tail_nn) p.hR)
lemma toll_nn : 0 ≤ p.toll :=
  mul_nonneg (mul_nonneg (by norm_num) (zero_le_one.trans p.kD)) p.bpos
lemma pair_nn : 0 ≤ p.pair := mul_nonneg (by norm_num)
  (add_nonneg (add_nonneg p.qpos (mul_nonneg (zero_le_one.trans p.kL) p.hR)) p.qpos)

lemma pay_nn : 0 ≤ p.pay := add_nonneg (add_nonneg p.gap_nn
  (mul_nonneg (Nat.cast_nonneg _) p.hR)) (add_nonneg p.hR
    (mul_nonneg (mul_nonneg (by norm_num) (zero_le_one.trans p.kL)) p.gap_nn))

end Window

lemma budget_cost (ι : Type) [Fintype ι] [DecidableEq ι] (n : ℕ) :
    Cost (params ι n) Window.budget := by
  let s := params ι n
  have k : Cost s Window.L := (Cost.radius s).nominal (n+2)
  have d : Cost s Window.D := k.nominal (n+2)
  have u : Cost s Window.M := Cost.work s
  have l := Cost.const s (by norm_num : (0:ℝ) ≤ 2)
  have o := Cost.const s zero_le_one
  have v := Cost.allowance s
  have a : Cost s Window.A := (l.add k).add u
  have q : Cost s Window.Q := a.pow _
  have j := Cost.const s (Nat.cast_nonneg (n+2))
  have m : Cost s Window.B := u.add ((d.loss.mul j).mul q)
  have x : Cost s Window.tail := (o.add k.loss).mul (v.add (v.pow _))
  have y : Cost s Window.gap := l.mul ((q.add x).add v)
  have t : Cost s Window.toll := ((Cost.const s (by norm_num : (0:ℝ) ≤ 6)).mul d.loss).mul m
  have p : Cost s Window.pay := (y.add (j.mul v)).add (v.add ((l.mul k.loss).mul y))
  have e : Cost s Window.pair := l.mul ((q.add (k.loss.mul v)).add q)
  exact (t.add p).add e

end Taylor
end HaefligerThurston.Prefix.Graded
