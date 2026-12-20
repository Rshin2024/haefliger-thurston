import FourierRoundChange
/-!
# Local row width recurrence independent of the global cycle width
-/
noncomputable section
namespace HaefligerThurston.Fourier.Tower.Round
open Finsupp hiding some
open Wall Wall.Tuples Wall.Tuples.Bridge
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open Wall.Tuples.Tensor Wall.Tuples.Relative
open Smooth Prefix Prefix.Graded Prefix.Torus AffinePlot.Sheets

variable {ι I J : Type} [Fintype ι] {D C k n m p r v ν L : ℕ}
  {s i : I} {j : J} {h : I → ℕ} {l : J → ℕ}
  {x : Col I (Actual ι)} {w : Col (I × J) (Actual ι)} {a b : Actual ι}
  {S : Scale.Tags I} {V : Scale.Tags J} {F : Set I} {P : Wall.Price}
  {X : Matrix (shape (Actual ι)) h} {Y : Matrix (shape (Actual ι)) l}
  {Z : ℕ → Set (Lifts ι)} {U : Set (Lifts ι)} {δ : ℝ}
  {g : Age.Grades h ν}

open Real

def localWidth (ι : Type) [Fintype ι] [DecidableEq ι] (n p : ℕ) (z : Mix.Profile)
    (D H L : ℕ) := (Mix.tariff ι n p z D H L).w D

def slope (ι : Type) [Fintype ι] [DecidableEq ι] (n p : ℕ) (z : Mix.Profile) (D : ℕ) :=
  Mix.degree ι n p z D * 2^D

def fixed (q k : ℕ) := (2:ℝ)^q * 3^k

def reserve (q k : ℕ) (W : ℝ) := max (log (2+fixed q k)/W) (k/W)

variable [DecidableEq ι] {z : Mix.Profile} {t : Bootstrap.Parameters}
  {T : Bootstrap.Tower t} {W : ℝ}

lemma polynomial (ι : Type) [Fintype ι] [DecidableEq ι] (n p : ℕ) (z : Mix.Profile)
    (D H L : ℕ) (hh : 1 ≤ (H:ℝ)) :
    (localWidth ι n p z D H L:ℝ) ≤ fixed (2^D) (slope ι n p z D) *
      (1+(L:ℝ))^(2^D)*(H:ℝ)^slope ι n p z D := by
  rw [localWidth,Mix.tariff,Mix.price_formula,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,
    Nat.cast_add,Nat.cast_add,Nat.cast_ofNat]
  have hl : (L:ℝ)+2 ≤ 2*(1+L:ℝ) := by linarith [Nat.cast_nonneg (α:=ℝ) L]
  have he : (H:ℝ)+2 ≤ 3*H := by linarith
  apply (mul_le_mul (pow_le_pow_left₀ (by positivity) hl (2^D))
    (pow_le_pow_left₀ (by positivity) he (slope ι n p z D))
    (by positivity) (by positivity)).trans
  rw [mul_pow,mul_pow,fixed]
  exact le_of_eq (by ring)

theorem recurring (T : Bootstrap.Tower t) (m : ℕ) (hw : 0<W)
    (x : log (2+(L:ℝ))/W ≤ T.w m)
    (d : ((2^D:ℕ):ℝ) ≤ t.d)
    (A : reserve (2^D) (slope ι n p z D) W ≤ t.A) :
    log (2+(localWidth ι n p z D (T.H m) L:ℝ))/W ≤ t.d*T.w m + t.A*(1+T.h m) := by
  have e := polynomial ι n p z D (T.H m) L (T.H_ge _)
  have h := Bootstrap.normalized_count (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (T.H_ge _) (by unfold fixed;positivity) e hw x
    ((le_max_left _ _).trans A) ((le_max_right _ _).trans A)
  exact h.trans (add_le_add (mul_le_mul_of_nonneg_right d (T.wnn m)) le_rfl)

omit [DecidableEq ι] in
theorem carry {α : ℝ} (T : Bootstrap.Tower t) (m : ℕ)
    (e : α*t.κ + 1 ≤ t.N) :
    Age.size T m true ≤ exp (-α*T.T (m+1)) := by
  change exp (-(t.N-1)*T.T m) ≤ _
  rw [exp_le_exp,T.geometric]
  linarith [mul_le_mul_of_nonneg_right e (T.time_pos m).le]

end HaefligerThurston.Fourier.Tower.Round
