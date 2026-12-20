import Orbit.Base
import Mathlib.GroupTheory.Perm.Fin

/-! # Cancellation of a signed staircase boundary

A consecutive swap pairs the interior terms with their negatives.
A cyclic permutation identifies the bottom with the oppositely signed top.
All cancellation is valid in an arbitrary additive commutative group.
-/
namespace HTOrbit.G
open Equiv Equiv.Perm

variable {p : ℕ} {G : Type} [AddCommGroup G]

private theorem interior_cancel (w : Perm (Fin p) → G) (a b : Fin p) (hab : a ≠ b)
    (hw : ∀ σ, w σ = w (σ * swap a b)) :
    ∑ σ, (sign σ : ℤ) • w σ = 0 := by
  apply Finset.sum_ninvolution (fun σ => σ * swap a b)
  · intro σ
    have hs : (sign (σ * swap a b) : ℤ) = -(sign σ : ℤ) := by
      simp [Perm.sign_mul,sign_swap hab]
    rw [hs,neg_smul,hw σ,add_neg_cancel]
  · intro σ _ he
    apply hab
    apply σ.injective
    simpa only [Perm.mul_apply,swap_apply_left] using
      (congrArg (fun τ : Perm (Fin p) => τ a) he).symm
  · exact fun _ => Finset.mem_univ _
  · intro σ
    rw [mul_assoc,swap_mul_self,mul_one]

private theorem rotation_sign [NeZero p] (σ : Perm (Fin p)) :
    (sign (σ * finRotate p) : ℤ) * (-1 : ℤ)^p = -(sign σ : ℤ) := by
  have hp := NeZero.ne p
  have h : (-1:ℤ)^(p-1) * (-1:ℤ)^p = -1 := by
    rw [← pow_add,show p-1+p = 2*(p-1)+1 by omega,pow_succ,pow_mul]
    simp
  rw [Perm.sign_mul,sign_finRotate,Units.val_mul,Units.val_pow_eq_pow_val]
  change (sign σ : ℤ) * (-1 : ℤ)^(p-1) * (-1:ℤ)^p = _
  rw [mul_assoc,h,mul_neg_one]

/-- Alternating cancellation with no division by two. -/
theorem cancel {p : ℕ} [NeZero p] {G : Type} [AddCommGroup G]
    (w : Perm (Fin p) → Fin (p+1) → G)
    (ends : ∀ σ, w σ 0 = w (σ * finRotate p) (Fin.last p))
    (inside : ∀ σ (j : Fin (p+1)) (a : 0 < j.val) (b : j.val < p),
      w σ j = w (σ * swap (⟨j.val-1,by omega⟩ : Fin p) ⟨j.val,b⟩) j) :
    ∑ σ, (sign σ : ℤ) • (∑ j, (-1:ℤ)^j.val • w σ j) = 0 := by
  let A (j : Fin (p+1)) := ∑ σ, (sign σ : ℤ) • ((-1:ℤ)^j.val • w σ j)
  have hends : A 0 = -A (Fin.last p) := by
    unfold A
    rw [← Finset.sum_neg_distrib]
    refine Fintype.sum_equiv (Equiv.mulRight (finRotate p)) _ _ ?_
    intro σ
    change (sign σ : ℤ) • ((-1:ℤ)^0 • w σ 0) =
      -((sign (σ * finRotate p) : ℤ) • ((-1:ℤ)^p • w (σ * finRotate p) (Fin.last p)))
    rw [pow_zero,one_smul,← mul_smul,rotation_sign,neg_smul,neg_neg,ends]
  have hlast : Fin.last p ≠ 0 := fun e =>
    NeZero.ne p (congrArg Fin.val e)
  simp_rw [Finset.smul_sum]
  rw [Finset.sum_comm]
  change ∑ j, A j = 0
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (p+1)))]
  rw [Finset.sum_eq_single_of_mem (Fin.last p) (Finset.mem_erase.mpr
    ⟨hlast,Finset.mem_univ _⟩)]
  · exact hends ▸ neg_add_cancel _
  intro j hj hne
  have ha : 0 < j.val :=
    Nat.pos_of_ne_zero fun e => (Finset.mem_erase.mp hj).1 (Fin.ext e)
  have hb : j.val < p :=
    lt_of_le_of_ne (Nat.le_of_lt_succ j.isLt) fun e => hne (Fin.ext e)
  apply interior_cancel (fun σ => (-1:ℤ)^j.val • w σ j)
    ⟨j.val-1,by omega⟩ ⟨j.val,hb⟩
  · exact fun he => (show j.val - 1 ≠ j.val by omega) (congrArg Fin.val he)
  · intro σ
    rw [inside σ j ha hb]

end HTOrbit.G
