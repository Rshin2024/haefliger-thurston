import TransportCore.WallGraphs
import Mathlib.Data.Nat.Choose.Bounds

/-! Concrete integer budgets polynomial in the frequency cutoff. -/
noncomputable section
namespace FiniteOrderTools.Wall.Tuples
open FiniteOrderTools.Refinement.Tuples
variable {F G I : Type} [Monoid F] [Monoid G] {h : I → ℕ}

variable {P : Price} {k j n r p : ℕ}

def allowance (H k : ℕ) := (H+2)^(2^k + 2^k)

lemma allowance_lower (H k : ℕ) : 2^(2^k + 2^k) ≤ allowance H k :=
  Nat.pow_le_pow_left (by omega) _

lemma allowance_faces (H k : ℕ) : 2^k+1 ≤ allowance H k := by
  apply le_trans _ (allowance_lower _ _)
  exact (Nat.succ_le_succ (Nat.le_add_right _ _)).trans Nat.lt_two_pow_self

lemma allowance_square (H k : ℕ) : allowance H k * allowance H k = allowance H (k+1) := by
  unfold allowance
  rw [←pow_add,pow_succ (2:ℕ) k,mul_two]

def pricing (H : ℕ) : Price where
  w := allowance H
  one i := (Nat.le_add_left _ _).trans (allowance_faces H i)
  times i := (allowance_square H i).le
  plus i := by
    rw [←allowance_square,←mul_two]
    exact Nat.mul_le_mul_left _ ((Nat.succ_le_succ (Nat.one_le_pow _ _ (by decide))).trans
      (allowance_faces H i))

def poly (H : ℕ) : Menu (pricing H) where
  depth k := 2^k
  plus k := by
    rw [pow_succ,mul_two]
    exact Nat.add_le_add_left (Nat.one_le_pow _ _ (by decide)) _
  times k := by rw [pow_succ,mul_two]
  faces := allowance_faces H
  shuffles k i j a b := (Nat.choose_le_two_pow _ _).trans
    ((Nat.pow_le_pow_right (by decide) (Nat.add_le_add a b)).trans (allowance_lower H k))

end FiniteOrderTools.Wall.Tuples
