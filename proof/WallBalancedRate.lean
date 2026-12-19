import WallBalanced
import Mathlib.Algebra.Group.Pi.Lemmas

/-! Cost of a balanced product and its identification with the
actual dependent product of the coordinate monoids. -/
noncomputable section
namespace HaefligerThurston.Wall.Tuples
open Finsupp HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples Tensor
variable {ι : Type} {Z : ι → Type} [∀ i, Monoid (Z i)] {k r p q n : ℕ}

namespace Block
open Test

variable (b : Block Z)

def equiv : b.space ≃* (∀ i, Z i) :=
  MulEquiv.ofBijective (MonoidHom.pi b.coord) b.bij

lemma equiv_apply (a : b.space) (i : ι) : b.equiv a i = b.coord i a := rfl

lemma log_bound (v : 0 < k) : 2^Nat.clog 2 k ≤ 2*k := by
  by_cases h : k ≤ 1
  · rw [Nat.clog_of_right_le_one h,pow_zero];omega
  have u := Nat.pow_pred_clog_lt_self (b:=2) (by decide) (show 1 < k by omega)
  rw [Nat.pred_eq_sub_one] at u
  have l := Nat.clog_pos (b:=2) (by decide) (show 1 < k by omega)
  have eq : 2^(Nat.clog 2 k-1)*2 = 2^Nat.clog 2 k := by
    rw [←pow_succ,Nat.sub_add_cancel l]
  omega

lemma power_bound (v : 0 < k) (s : ℕ) :
    s^Nat.clog 2 k ≤ (2*k)^s := by
  calc
    _ ≤ (2^s)^Nat.clog 2 k := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
    _ = (2^Nat.clog 2 k)^s := by rw [←pow_mul,←pow_mul,mul_comm s]
    _ ≤ _ := Nat.pow_le_pow_left (log_bound v) _

def exponent (p : ℕ) := multiplier p (rowFactor (p+1))

lemma polynomial (v : 0 < k) :
    leafWidth p (Nat.clog 2 k) ≤ (2*k)^exponent p := power_bound v _

lemma polynomial_shift (v : 0 < k) :
    2^heightLoss p (Nat.clog 2 k) ≤ (2*k)^(2*(p+1)) := by
  rw [heightLoss,mul_comm,pow_mul]
  exact Nat.pow_le_pow_left (log_bound v) _

theorem product_estimate [Fintype ι] [Nonempty ι] (Z : ι → Type) [∀ i, Monoid (Z i)] :
    ∃ b : Block Z, b.Valid (Nat.clog 2 (Fintype.card ι)) ∧
      ∀ C p, (b.test C).bounded b.con p (heightLoss p (Nat.clog 2 (Fintype.card ι)))
        ((2*Fintype.card ι)^exponent p) := by
  obtain ⟨A,e⟩ := balanced Z
  exact ⟨A,e,fun C p => adjust_rate (e.bounded C p) (le_refl _) (polynomial Fintype.card_pos)⟩

end Block
end HaefligerThurston.Wall.Tuples
