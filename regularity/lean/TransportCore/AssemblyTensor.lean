import TransportCore.AssemblyArrays
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Group.Submonoid.BigOperators

/-!
# The reduced tensor summand for the binary product test

One reduced complex is based in positive degrees. Its differential
is an integral column-finite matrix. The other can be any reduced
complex in the sense that its degree-zero chains vanish. We construct
the signed differential on finite columns, check its square, and below
use leading columns to fill mixed cycles.
-/

namespace FiniteOrderTools.Assembly
noncomputable section

open Refinement Finsupp

variable {J V : Type} [AddCommGroup V]

def scalar (a : J → J →₀ ℤ) : (J →₀ ℤ) →+ (J →₀ ℤ) :=
  Finsupp.liftAddHom (fun j => zmultiplesHom _ (a j))

structure Basis (J : Type) where
  deg : J → ℕ
  positive : ∀ i, 0 < deg i
  a : J → J →₀ ℤ
  strict : ∀ i j, a i j ≠ 0 → deg i = deg j + 1
  sq : ∀ i, scalar a (a i) = 0

namespace Basis

variable (R : Basis J) (X : Complex V)

def unit (x : V) : (J →₀ ℤ) →+ (J →₀ V) := mapRange.addMonoidHom (zmultiplesHom V x)

@[simp] lemma unit_apply (x : V) (s : J →₀ ℤ) (j : J) : unit x s j = s j • x := rfl

@[simp] lemma unit_single (x : V) (j : J) (n : ℤ) :
    unit x (single j n) = single j (n • x) := by
  rw [unit,mapRange.addMonoidHom_apply,mapRange_single,zmultiplesHom_apply]

def row (i : J) : V →+ (J →₀ V) where
  toFun x := unit x (R.a i)
  map_zero' := by ext; simp
  map_add' x y := by ext; simp [smul_add]

@[simp] lemma row_apply (i j : J) (x : V) : R.row i x j = R.a i j • x := rfl

def horizontal : (J →₀ V) →+ (J →₀ V) := Finsupp.liftAddHom R.row

def vertical : (J →₀ V) →+ (J →₀ V) :=
  Finsupp.liftAddHom (fun i => (singleAddHom i).comp ((sign _ (R.deg i)).comp X.d))

def diff : (J →₀ V) →+ (J →₀ V) := R.vertical X + R.horizontal

@[simp] lemma horizontal_single (i : J) (x : V) :
    R.horizontal (single i x) = R.row i x := liftAddHom_apply_single _ _ _

lemma horizontal_unit (s : J →₀ ℤ) (x : V) :
    R.horizontal (unit x s) = unit x (scalar R.a s) := by
  induction s using Finsupp.induction with
  | zero => simp
  | single_add i n s _ _ ih =>
    rw [map_add,map_add,ih,map_add (scalar _),map_add,unit_single,horizontal_single]
    congr 1
    rw [scalar,liftAddHom_apply_single,zmultiplesHom_apply,map_zsmul]
    rw [map_zsmul]
    rfl

lemma horizontal_sq (x : J →₀ V) : R.horizontal (R.horizontal x) = 0 := by
  induction x using Finsupp.induction with
  | zero => simp
  | single_add i v _ _ _ ih =>
    rw [map_add,map_add,ih,add_zero,horizontal_single]
    change R.horizontal (unit v (R.a i)) = 0
    rw [horizontal_unit,R.sq,map_zero]

@[simp] lemma vertical_single (i : J) (x : V) :
    R.vertical X (single i x) = single i (sign _ (R.deg i) (X.d x)) :=
  liftAddHom_apply_single _ _ _

lemma vertical_apply (x : J →₀ V) (i : J) :
    R.vertical X x i = sign _ (R.deg i) (X.d (x i)) := by
  induction x using Finsupp.induction with
  | zero => simp
  | single_add j v _ _ _ ih =>
    rw [map_add,vertical_single,Finsupp.add_apply,ih,Finsupp.add_apply,map_add,map_add]
    by_cases h : i = j
    · subst j
      simp
    · simp [single_eq_of_ne h]

lemma anticommute (x : J →₀ V) :
    R.vertical X (R.horizontal x) = -R.horizontal (R.vertical X x) := by
  induction x using Finsupp.induction with
  | zero => simp
  | single_add i v _ _ _ ih =>
    rw [map_add,map_add,ih,map_add (R.vertical X),map_add,neg_add]
    congr 1
    rw [horizontal_single,vertical_single,horizontal_single]
    ext j
    rw [vertical_apply,row_apply,Finsupp.neg_apply,row_apply,map_zsmul,map_zsmul]
    by_cases e : R.a i j = 0
    · simp [e]
    · rw [R.strict i j e,sign_succ,smul_neg,neg_neg]

def grade (n : ℕ) : AddSubgroup (J →₀ V) where
  carrier := {x | ∀ j, x j ∈ X.chain (n-R.deg j)}
  zero_mem' _ := AddSubgroup.zero_mem _
  add_mem' hx hy j := AddSubgroup.add_mem _ (hx j) (hy j)
  neg_mem' hx j := AddSubgroup.neg_mem _ (hx j)

lemma horizontal_down {n : ℕ} {x : J →₀ V} (h : x ∈ R.grade X (n+1)) :
    R.horizontal x ∈ R.grade X n := by
  rw [horizontal,liftAddHom_apply,Finsupp.sum]
  apply sum_mem
  intro i _ j
  rw [row_apply]
  by_cases e : R.a i j = 0
  · rw [e,zero_smul]
    exact AddSubgroup.zero_mem _
  · have v := h i
    rw [R.strict i j e,Nat.add_sub_add_right] at v
    exact AddSubgroup.zsmul_mem _ v _

lemma above (reduced : X.chain 0 = ⊥) {n : ℕ} {x : J →₀ V} (h : x ∈ R.grade X n)
    (i : J) (hi : n ≤ R.deg i) : x i = 0 := by
  have e := h i
  rwa [Nat.sub_eq_zero_of_le hi,reduced,AddSubgroup.mem_bot] at e

lemma down (reduced : X.chain 0 = ⊥) {n : ℕ} {x : J →₀ V} (h : x ∈ R.grade X (n+1)) :
    R.diff X x ∈ R.grade X n := by
  apply AddSubgroup.add_mem _ _ (R.horizontal_down X h)
  intro i
  rw [vertical_apply]
  rcases le_or_gt (n+1) (R.deg i) with a|a
  · rw [R.above X reduced h _ a,map_zero,map_zero]
    exact AddSubgroup.zero_mem _
  · have e := h i
    rw [show n+1-R.deg i = n-R.deg i+1 by omega] at e
    exact sign_mem _ (X.down _ _ e)

lemma square (reduced : X.chain 0 = ⊥) {n : ℕ} {x : J →₀ V} (h : x ∈ R.grade X n) :
    R.diff X (R.diff X x) = 0 := by
  have vv : R.vertical X (R.vertical X x) = 0 := by
    ext i
    rw [vertical_apply,vertical_apply,sign_natural,sign_twice]
    cases e : n - R.deg i with
    | zero => rw [R.above X reduced h i (by omega),map_zero,map_zero]; rfl
    | succ k =>
      have v := h i
      rw [e] at v
      exact X.sq k _ v
  rw [diff,AddMonoidHom.add_apply,AddMonoidHom.add_apply,map_add,map_add,
      vv,anticommute,horizontal_sq,zero_add,add_zero,neg_add_cancel]

def cross (reduced : X.chain 0 = ⊥) : Complex (J →₀ V) where
  chain := R.grade X
  d := R.diff X
  down _ _ h := R.down X reduced h
  sq _ _ h := R.square X reduced h

end Basis

end
end FiniteOrderTools.Assembly
