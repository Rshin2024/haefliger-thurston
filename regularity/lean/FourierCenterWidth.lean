import FourierCenterInitial
/-!
# Uniform natural-number widths for all central tensor products

The ambient precision N+2 and the bound p on column degree are fixed
in advance. The width and two to the internal height loss are bounded
by explicit powers of M+2 for every natural M at least H.
-/
noncomputable section
namespace HaefligerThurston.Fourier.Center
open Smooth Prefix Prefix.Graded Prefix.Torus Wall Wall.Tuples Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι] {H : Radius} {N m M p : ℕ}

def axisExponent (ι : Type) [Fintype ι] (N : ℕ) :=
  1 + (3*(N+2)+1)*Fintype.card ι

def widthExponent (ι : Type) [Fintype ι] (N p : ℕ) := axisExponent ι N * Block.exponent p

def heightExponent (ι : Type) [Fintype ι] (N p : ℕ) := axisExponent ι N * (2*(p+1))

lemma key_polynomial (ι : Type) [Fintype ι] [DecidableEq ι]
    (e : m≤N) (h : H.val ≤ M) :
    Fintype.card (Key ι H m) ≤ (3*(N+2)*(M+2))^Fintype.card ι := by
  have hk := key_count ι H m
  have hh := H.property
  have h₁ : ((m+1:ℕ):ℝ)*H.val ≤ ((N+1:ℕ):ℝ)*M :=
    mul_le_mul (Nat.cast_le.mpr (Nat.succ_le_succ e)) h (by positivity) (by positivity)
  have h₂ : 3*(Stage.topRadius H m + 1) ≤ 3*((N:ℝ)+2)*((M:ℝ)+2) := by
    unfold Stage.topRadius
    push_cast at h₁ ⊢
    nlinarith
  have h₃ := (Stage.topRadius_one H m)
  have he := hk.trans (pow_le_pow_left₀ (by positivity) h₂ (Fintype.card ι))
  exact_mod_cast he

lemma axes_power (ι : Type) [Fintype ι] [DecidableEq ι]
    (e : m≤N) (h : H.val ≤ M) :
    2*Fintype.card (Key ι H m) ≤ (M+2)^axisExponent ι N := by
  have hk := key_polynomial ι e h
  have hc : 3*(N+2) ≤ (M+2)^(3*(N+2)) :=
    Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) _)
  have hd := Nat.mul_le_mul_right (M+2) hc
  rw [←pow_succ] at hd
  rw [axisExponent,pow_add,pow_one,pow_mul]
  exact Nat.mul_le_mul (by omega) (hk.trans (Nat.pow_le_pow_left hd _))

theorem width_le (ι : Type) [Fintype ι] [DecidableEq ι] (p : ℕ)
    (e : m≤N) (h : H.val ≤ M) :
    width ι H m p ≤ (M+2)^widthExponent ι N p := by
  rw [widthExponent,pow_mul]
  exact (Block.polynomial (key_positive ι H m)).trans
    (Nat.pow_le_pow_left (axes_power ι e h) _)

theorem height_le (ι : Type) [Fintype ι] [DecidableEq ι] (p : ℕ)
    (e : m≤N) (h : H.val ≤ M) :
    2^height ι H m p ≤ (M+2)^heightExponent ι N p := by
  rw [heightExponent,pow_mul]
  exact (Block.polynomial_shift (key_positive ι H m)).trans
    (Nat.pow_le_pow_left (axes_power ι e h) _)

theorem width_ceiling (ι : Type) [Fintype ι] [DecidableEq ι] (H : Radius) (p : ℕ)
    (e : m≤N) : width ι H m p ≤ (⌈H.val⌉₊+2)^widthExponent ι N p :=
  width_le ι p e (Nat.le_ceil _)

end HaefligerThurston.Fourier.Center
