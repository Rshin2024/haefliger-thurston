import InterpBasis
import Mathlib.Data.List.FinRange
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp

/-! Noncommutative distribution of an ordered product of finite sums.
The order does not depend on the choice of summand. -/
namespace HaefligerThurston.Interpolation
variable {P J A : Type} [DecidableEq P] [Fintype P] [Fintype J] [Ring A]

private def exchange (p : P) : (J × (P → J)) ≃ (J × (P → J)) where
  toFun x := (x.2 p,Function.update x.2 p x.1)
  invFun x := (x.2 p,Function.update x.2 p x.1)
  left_inv x := by simp
  right_inv x := by simp

lemma sum_cons (g : P → J → A) (p : P) (l : List P) (h : p ∉ l) :
    Fintype.card J • (∑ a : P → J, ((p::l).map fun i => g i (a i)).prod) =
    (∑ j, g p j) * ∑ a : P → J, (l.map fun i => g i (a i)).prod := by
  let f := fun x : J × (P → J) => ((p::l).map fun i => g i (x.2 i)).prod
  let k := fun x : J × (P → J) => g p x.1 * (l.map fun i => g i (x.2 i)).prod
  have eq : ∀ x, f x = k (exchange p x) := by
    rintro ⟨j,a⟩
    simp only [f,k,exchange,Equiv.coe_fn_mk,List.map_cons,List.prod_cons]
    congr 2
    apply List.map_congr_left
    intro i hi
    rw [Function.update_of_ne (show i ≠ p by rintro rfl;exact h hi)]
  have e := Fintype.sum_equiv (exchange p) f k eq
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at e
  rw [Finset.sum_mul]
  simpa only [f,k,Finset.sum_const, Finset.card_univ, Finset.mul_sum] using e

lemma sum_list (g : P → J → A) (l : List P) (hl : l.Nodup) :
    (Fintype.card J ^ l.length) • (∑ a : P → J, (l.map fun i => g i (a i)).prod) =
    Fintype.card (P → J) • (l.map fun i => ∑ j, g i j).prod := by
  induction l with
  | nil => simp
  | cons p l ih =>
    obtain ⟨h,hl⟩ := List.nodup_cons.mp hl
    rw [List.length_cons, pow_succ, mul_smul, sum_cons g p l h,
        ← mul_smul_comm, ih hl, List.map_cons,List.prod_cons,mul_smul_comm]

lemma full_length (l : List P) (hl : l.Nodup) (cover : ∀ p, p ∈ l) :
    l.length = Fintype.card P := by
  have h : l.toFinset = Finset.univ := by ext p; simp [cover]
  rw [←List.toFinset_card_of_nodup hl,h,Finset.card_univ]

theorem assignment_product (k : Type) [Field k] [CharZero k] [Algebra k A] [Nonempty J]
    (g : P → J → A) (l : List P) (hl : l.Nodup) (cover : ∀ p, p ∈ l) :
    (∑ a : P → J, (l.map fun i => g i (a i)).prod) =
    (l.map fun i => ∑ j, g i j).prod := by
  have e := sum_list g l hl
  rw [full_length l hl cover, ← Fintype.card_fun] at e
  have hn : (Fintype.card (P → J) : k) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  apply (smul_right_injective _ hn)
  simpa only [Nat.cast_smul_eq_nsmul] using e

omit [DecidableEq P] [Fintype P] in
theorem scalar_product {R : Type} [CommRing R] [Algebra R A] (g : P → A)
    (r : P → R) (l : List P) :
    (l.map fun i => r i • g i).prod = (l.map r).prod • (l.map g).prod := by
  induction l with
  | nil => simp
  | cons p l ih => simp only [List.map_cons,List.prod_cons,ih,smul_mul_smul_comm]

theorem scalar_product_full {R : Type} [CommRing R] [Algebra R A] (g : P → A)
    (r : P → R) (l : List P) (hl : l.Nodup) (cover : ∀ p, p ∈ l) :
    (l.map fun i => r i • g i).prod = (∏ p, r p) • (l.map g).prod := by
  have h : l.toFinset = Finset.univ := by ext p; simp [cover]
  rw [scalar_product, ← List.prod_toFinset r hl,h]

end HaefligerThurston.Interpolation
