import FourierMixResult
import BridgeReadCost
/-!
# An explicit local price and its polynomial dependence on width

For an old local width L the exponent of L+2 is exactly 2^i at
level i. Its value is independent of precision and of all radii. The
frequency exponent can depend on the finite analytic program.
-/
noncomputable section
namespace HaefligerThurston.Fourier.Tower.Mix
open Smooth Prefix Prefix.Graded Prefix.Torus AffinePlot.Sheets
open Wall Wall.Tuples Wall.Tuples.Bridge Real

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {n k j K M L l i D p m r : ℕ} {U : Set (Lifts ι)}
  {t : Bootstrap.Parameters} {X : Bootstrap.Tower t}
  {z : Profile} {P : Wall.Price} {c : ℕ→ℝ} {θ α W : ℝ}

def degree (ι : Type) [Fintype ι] [DecidableEq ι] (n p : ℕ) (z : Profile) (D : ℕ) :=
  2^bill ι n p z D + 2^bill ι n p z D

def price (A M L : ℕ) : Wall.Price where
  w i := ((L+2)*(M+2)^A)^(2^i)
  one i := Nat.one_le_iff_ne_zero.mpr (by positivity)
  times i := by rw [←pow_add,pow_succ (2:ℕ),mul_two]
  plus i := by
    rw [←mul_two,pow_succ (2:ℕ),pow_mul,sq]
    apply Nat.mul_le_mul_left
    exact (by omega : 2≤L+2).trans
      ((Nat.le_mul_of_pos_right _ (by positivity : 0<(M+2)^A)).trans
        (Nat.le_self_pow (by positivity) _))

lemma price_formula (A M L i : ℕ) :
    (price A M L).w i = (L+2)^(2^i) * (M+2)^(A*2^i) := by
  simp only [price,mul_pow,pow_mul]

lemma first_price (ι : Type) [Fintype ι] [DecidableEq ι] (n p : ℕ) (z : Profile) (D M L : ℕ) :
    reserved ι n p z D M ≤ (price (degree ι n p z D) M L).w 0 := by
  rw [price_formula,pow_zero,mul_one,pow_one]
  exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)

lemma room_price {H : Radius} {s : Schedule ι H n} (v : Permit s U z P D p) :
    v.guard.scale.Room p := by
  have h : p ≤ bill ι n p z D := by unfold bill;omega
  exact ((Nat.pow_le_pow_right (by decide : 0<2) h).trans
    ((Nat.le_succ _).trans (allowance_faces _ _))).trans (v.budget le_rfl 0)

def roomCost (A D : ℕ) (ε W : ℝ) := 2*ε + (W+3*ε*A)*(2:ℝ)^D

lemma roomCost_small (A D : ℕ) (hθ : 0<θ) :
    ∃ W ε : ℝ, 0<W ∧ 0<ε ∧ ε≤θ ∧ roomCost A D ε W ≤ θ := by
  let B := 2+(1+3*(A:ℝ))*2^D
  have hb : 1≤B := by unfold B;linarith [show 0≤(1+3*(A:ℝ))*2^D by positivity]
  let u := θ/B
  have hu : 0<u := div_pos hθ (zero_lt_one.trans_le hb)
  refine ⟨u,u,hu,hu,div_le_self hθ.le hb,?_⟩
  have he : u*B=θ := div_mul_cancel₀ _ (by linarith)
  exact le_of_eq (by rw [←he];unfold roomCost B;ring)

lemma roomCost_mono (A D : ℕ) {ε ε' : ℝ} (h : ε≤ε') (W : ℝ) :
    roomCost A D ε W ≤ roomCost A D ε' W := by
  unfold roomCost
  gcongr

lemma walk_bound (ok : X.Ready i) (w : log (2+(L:ℝ)) ≤ W*X.T i)
    {A : ℕ} (h : roomCost A D t.ε W ≤ θ) :
    ((2*(price A (X.H i) L).w D+2:ℕ):ℝ) ≤ Tower.allowance X i θ := by
  let T := X.T i
  let R := Tower.allowance X i t.ε
  have hr : 2≤R := allowance_two _ _ le_rfl
  have hh : (X.H i:ℝ) ≤ R := radius_allowance ok le_rfl
  have he : (X.H i:ℝ)+2 ≤ exp (3*t.ε*T) := by
    rw [mul_assoc,show (3:ℝ)=(↑(3:ℕ):ℝ) by norm_num,exp_nat_mul]
    change _ ≤ R^3
    have hs := mul_le_mul_of_nonneg_right (by nlinarith : (2:ℝ)≤R^2) (by linarith : 0≤R)
    nlinarith
  have ha : (L:ℝ)+2 ≤ exp (W*T) := by
    rw [add_comm]
    exact (log_le_iff_le_exp (by positivity)).mp w
  have hq : ((price A (X.H i) L).w D:ℝ) ≤ exp (((W+3*t.ε*A)*2^D)*T) := by
    rw [show (W+3*t.ε*A)*2^D*T = ((↑(2^D:ℕ)):ℝ)*(W*T+A*(3*t.ε*T)) by
      push_cast;ring,exp_nat_mul,exp_add,exp_nat_mul]
    change (↑(((L+2)*(X.H i+2)^A)^(2^D):ℕ):ℝ) ≤ _
    rw [Nat.cast_pow,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_add,Nat.cast_ofNat]
    exact pow_le_pow_left₀ (by positivity)
      (mul_le_mul ha (pow_le_pow_left₀ (by positivity) he _) (by positivity) (by positivity)) _
  apply le_trans _ (exp_le_exp.mpr (mul_le_mul_of_nonneg_right h (X.time_pos i).le))
  rw [roomCost,add_mul,exp_add]
  have hd : 4 ≤ exp (2*t.ε*X.T i) := by
    rw [mul_assoc,two_mul,exp_add]
    change 4≤R*R
    nlinarith
  have hu := (price A (X.H i) L).one D
  push_cast
  apply le_trans _ (mul_le_mul hd hq (Nat.cast_nonneg _) (exp_pos _).le)
  have hu' : 1 ≤ ((price A (X.H i) L).w D:ℝ) := by exact_mod_cast hu
  linarith

end HaefligerThurston.Fourier.Tower.Mix
