import PrefixJetLabels
/-!
# One cost exponent for the Fourier cluster operations

The exponent depends on precision and dimension only. It handles the
formal and actual products, both graph replacements, and the smallness
conditions on the derivatives and the choice of actual lift.
-/
noncomputable section
namespace HaefligerThurston.Fourier
open Smooth Prefix Prefix.Graded Prefix.Torus

def prodExp (ι : Type) [Fintype ι] [DecidableEq ι] (n : ℕ) :=
  (uniform_product ι n).choose

def shortExp (ι : Type) [Fintype ι] [DecidableEq ι] (n : ℕ) :=
  (Stage.short_product ι n).choose

def logExp (ι : Type) [Fintype ι] [DecidableEq ι] (n : ℕ) :=
  (Taylor.uniform ι n).choose

def derivative (ι : Type) [Fintype ι] [DecidableEq ι] (n : ℕ) (H R : ℝ) :=
  6*loss ι (nominal H (n+2))*Stage.size ι n H 1 (R+R^shortExp ι n)

def price (ι : Type) [Fintype ι] [DecidableEq ι] (n : ℕ) (H R : ℝ) :=
  derivative ι n H R + Stage.productPrice ι n n R +
    (R+2*R^logExp ι n+R^prodExp ι n) + 4*work ι H R (n+2)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ} {H h R t : ℝ}

lemma price_cost (ι : Type) [Fintype ι] [DecidableEq ι] (n : ℕ) :
    Cost (Taylor.params ι n) (fun p => price ι n p.H p.R) := by
  let s := Taylor.params ι n
  have l := ((Cost.radius s).nominal (n+2)).loss
  have v := Cost.allowance s
  have a := v.pow (shortExp ι n)
  have b := v.pow (prodExp ι n)
  have c := v.pow (logExp ι n)
  have d := Cost.const s (Nat.cast_nonneg (n+2))
  have e := (Cost.const s zero_le_one).mul ((l.mul d).mul (v.add a))
  have f := ((Cost.const s (by norm_num : (0:ℝ) ≤ 6)).mul l).mul e
  have g := a.add (((Cost.const s (by norm_num : (0:ℝ) ≤ 4)).mul b).add
    ((Cost.const s (by norm_num : (0:ℝ) ≤ 12)).mul v))
  exact ((f.add g).add ((v.add ((Cost.const s (by norm_num : (0:ℝ) ≤ 2)).mul c)).add b)).add
    ((Cost.const s (by norm_num : (0:ℝ) ≤ 4)).mul (Cost.work s))

def exponent (ι : Type) [Fintype ι] [DecidableEq ι] (n : ℕ) :=
  (price_cost ι n).bound.choose + 1

lemma exponent_pos (ι : Type) [Fintype ι] [DecidableEq ι] (n : ℕ) : 1 ≤ exponent ι n :=
  Nat.succ_pos _

lemma price_le (ι : Type) [Fintype ι] [DecidableEq ι] (n : ℕ) (u : Graded.Range t H h R) :
    price ι n H R ≤ R ^ exponent ι n := by
  let p : Taylor.Window ι n := ⟨t,H,h,R,u⟩
  exact ((price_cost ι n).bound.choose_spec p).trans
    (pow_le_pow_right₀ (by change 1 ≤ R;linarith [u.large]) (Nat.le_succ _))

structure Prices (ι : Type) [Fintype ι] [DecidableEq ι] (n : ℕ) (H R : ℝ) : Prop where
  derivative : Fourier.derivative ι n H R ≤ R^exponent ι n
  product : Stage.productPrice ι n n R ≤ R^exponent ι n
  logs : R+2*R^logExp ι n ≤ R^exponent ι n
  actual : R^prodExp ι n ≤ R^exponent ι n
  chart : 4*work ι H R (n+2) ≤ R^exponent ι n

lemma prices (ι : Type) [Fintype ι] [DecidableEq ι] (n : ℕ) (u : Graded.Range t H h R) :
    Prices ι n H R := by
  have hr : 0 ≤ R := by linarith [u.large]
  have hL := nom_one (u.inner.trans u.outer) (show 2 ≤ n+2 by omega)
  have hk := (basic ι (zero_le_one.trans hL)).1
  have hd : 0 ≤ derivative ι n H R := by unfold derivative Stage.size;positivity
  have hp : 0 ≤ Stage.productPrice ι n n R := by unfold Stage.productPrice;positivity
  have hq : 0 ≤ R+2*R^logExp ι n := by positivity
  have hv : 0 ≤ R^prodExp ι n := by positivity
  have hw : 0 ≤ work ι H R (n+2) := by unfold work;positivity
  have e := price_le ι n u
  unfold price at e
  constructor <;> linarith

lemma Prices.ready (a : Prices ι n H R) (ht : 0≤t) (hs : t*R^exponent ι n ≤ 1) :
    Stage.ready ι n H t (R+R^shortExp ι n) := by
  have e := (mul_le_mul_of_nonneg_left a.derivative ht).trans hs
  unfold Stage.ready Stage.size
  unfold Fourier.derivative Stage.size at e
  linarith

lemma Prices.logs_small (a : Prices ι n H R) (ht : 0≤t) (hr : 0≤R)
    (hs : t*R^exponent ι n ≤ 1) : t*R^logExp ι n ≤ 1 := by
  have e : R^logExp ι n ≤ R^exponent ι n :=
    (by linarith [a.logs,pow_nonneg hr (logExp ι n)])
  exact (mul_le_mul_of_nonneg_left e ht).trans hs

end HaefligerThurston.Fourier
