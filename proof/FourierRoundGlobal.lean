import FourierRoundFinite
/-!
# Separate local and global widths for paired outputs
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

def globalWidth (p M E : ℕ) := (M+1)*(1+E)^(p+3)

lemma chain_le (p M E : ℕ) : M*E ≤ globalWidth p M E := by
  have h : 1+E ≤ (1+E)^(p+3) := Nat.le_self_pow (by omega) _
  exact Nat.mul_le_mul (Nat.le_succ _) ((Nat.le_add_left _ _).trans h)

lemma local_le (p M E : ℕ) : E ≤ globalWidth p M E := by
  have h : 1+E ≤ (1+E)^(p+3) := Nat.le_self_pow (by omega) _
  exact (Nat.le_add_left _ _).trans (h.trans (Nat.le_mul_of_pos_left _ (by omega)))

lemma global_le (p M E : ℕ) : 1 ≤ globalWidth p M E :=
  Nat.one_le_iff_ne_zero.mpr (by unfold globalWidth;positivity)

lemma closure_le {a b E M : ℕ} (p : ℕ) (ha : a ≤ M*E) (hb : b≤1) :
    (a+b)*(1+E)^p*(1+E) ≤ globalWidth p M E := by
  have h : a+b ≤ (M+1)*(1+E) := by rw [Nat.succ_mul,mul_add];omega
  apply (Nat.mul_le_mul_right (1+E) (Nat.mul_le_mul_right ((1+E)^p) h)).trans
  rw [mul_assoc,mul_assoc,globalWidth]
  apply Nat.mul_le_mul_left
  rw [←pow_succ,←pow_succ']
  exact Nat.pow_le_pow_right (by omega) (by omega)

def globalPower (p a D : ℕ) := a+2^D*(p+3)
def globalSlope (p b : ℕ) := b*(p+3)
def globalConstant (C : ℝ) (p D b : ℕ) := (C+1)*(1+fixed (2^D) b)^(p+3)

lemma global_polynomial {C : ℝ} {a b G M E : ℕ} {H : ℝ} (hh : 1≤H)
    (hm : (M:ℝ) ≤ C*(1+G:ℝ)^a)
    (he : (E:ℝ) ≤ fixed (2^D) b * (1+G:ℝ)^(2^D) * H^b) (p : ℕ) :
    (globalWidth p M E:ℝ) ≤ globalConstant C p D b *
      (1+G:ℝ)^globalPower p a D * H^globalSlope p b := by
  let X : ℝ := 1+G
  have hx : 1≤X := le_add_of_nonneg_right (Nat.cast_nonneg _)
  have h₀ : (M:ℝ)+1 ≤ (C+1)*X^a := by
    rw [add_mul,one_mul]
    exact add_le_add hm (one_le_pow₀ hx)
  have h₁ : 1+(E:ℝ) ≤ (1+fixed (2^D) b)*X^(2^D)*H^b := by
    rw [add_mul,one_mul,add_mul]
    exact add_le_add (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hx) (one_le_pow₀ hh)) he
  rw [globalWidth,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_add,Nat.cast_one]
  apply (mul_le_mul h₀ (pow_le_pow_left₀ (by positivity) h₁ (p+3))
    (by positivity) ((by positivity : (0:ℝ)≤M+1).trans h₀)).trans
  unfold globalPower globalConstant globalSlope X
  rw [pow_add (1+G:ℝ) a,pow_mul,pow_mul,mul_pow,mul_pow]
  exact le_of_eq (by ring)

end HaefligerThurston.Fourier.Tower.Round
