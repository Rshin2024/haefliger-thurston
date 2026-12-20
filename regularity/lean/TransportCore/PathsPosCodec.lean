import TransportCore.PathsPosRow

/-!
# Splitting an old coefficient into labels at fixed degree

The splitting may be chosen anew for each finite set of occurring
coefficients. We use only integral linearity within that set and its
span. There is no compatibility hypothesis with other degrees.
-/

noncomputable section
namespace FiniteOrderTools.Paths.Pos
open Refinement Refinement.Tuples
open Finsupp (single singleAddHom liftAddHom liftAddHom_apply_single)
open scoped Classical

variable {X A : Type} [AddCommGroup A] {P Q : A → Prop} {F : ℕ}

def linear (A : Type) [AddCommGroup A] : (A →₀ ℤ) →+ A :=
  (Finsupp.linearCombination ℤ id).toAddMonoidHom

lemma linear_one (a : A) (m : ℤ) : linear A (single a m) = m • a := by
  rw [linear,LinearMap.toAddMonoidHom_coe,Finsupp.linearCombination_single];rfl

def unit (Q : A → Prop) (v : A →₀ ℤ) := ∃ b, Q b ∧ single b 1 = v

def Splits (P Q : A → Prop) (F : ℕ) :=
  ∀ S : Finset A, (∀ a ∈ S, P a) →
    ∃ e : A →+ A →₀ ℤ, ∀ a ∈ S, linear A (e a) = a ∧ Terms (unit Q) F (e a)

def times (x : X) [AddCommGroup X] : ℤ →+ X where
  toFun m := m • x
  map_zero' := zero_smul _ _
  map_add' _ _ := add_smul _ _ _

def name (l : List X) : (A →₀ ℤ) →+ A →₀ Raw X :=
  liftAddHom fun a => (singleAddHom a).comp (times (word l))

omit [AddCommGroup A] in
lemma name_one (l : List X) (a : A) (m : ℤ) :
    name l (single a m) = single a (m • word l) := by rw [name,liftAddHom_apply_single];rfl

omit [AddCommGroup A] in
lemma name_apply (l : List X) (v : A →₀ ℤ) (a : A) : name l v a = v a • word l := by
  induction v using Finsupp.induction with
  | zero => simp
  | single_add b m v _ _ ih =>
    rw [map_add,Finsupp.add_apply,name_one,ih,Finsupp.add_apply,add_smul]
    by_cases e : a=b
    · subst b;rw [Finsupp.single_eq_same,Finsupp.single_eq_same]
    rw [Finsupp.single_eq_of_ne e,Finsupp.single_eq_of_ne e,zero_smul]

def record (X : Type) (e : A →+ A →₀ ℤ) : Row X A →+ A →₀ Raw X :=
  liftAddHom fun l => (name l).comp e

lemma record_single (e : A →+ A →₀ ℤ) (l : List X) (a : A) :
    record X e (single l a) = name l (e a) := liftAddHom_apply_single _ _ _

lemma record_attach (e : A →+ A →₀ ℤ) (a : A) (z : Raw X) (b : A) :
    record X e (attach a z) b = e a b • z := by
  induction z using FreeAbelianGroup.induction_on with
  | zero => simp
  | add _ _ x y => rw [map_add,map_add,Finsupp.add_apply,x,y,smul_add]
  | neg _ x => rw [map_neg,map_neg,Finsupp.neg_apply,x,smul_neg]
  | of l =>
    change record _ e (attach a (word l)) _ = _ • word l
    rw [attach_word,record_single,name_apply]

lemma record_chain (e : A →+ A →₀ ℤ) (v : Row X A) (a : A) :
    boundary X (record X e v a) = record X e (pos X A v) a := by
  induction v using Finsupp.induction with
  | zero => simp
  | single_add l b v _ _ ih =>
    rw [map_add,Finsupp.add_apply,map_add,ih,map_add,map_add,Finsupp.add_apply,
      record_single,name_apply,map_zsmul,boundary_word,pos_single,record_attach]

def recover (X A : Type) [AddCommGroup A] : (A →₀ Raw X) →+ Row X A := liftAddHom attach

lemma recover_single (a : A) (z : Raw X) : recover X A (single a z) = attach a z :=
  liftAddHom_apply_single _ _ _

lemma recover_name (l : List X) (v : A →₀ ℤ) :
    recover X A (name l v) = single l (linear A v) := by
  induction v using Finsupp.induction with
  | zero => simp
  | single_add a m v _ _ ih =>
    rw [map_add,map_add,ih,name_one,recover_single,map_zsmul,attach_word,map_add,linear_one,
      Finsupp.single_add,Finsupp.smul_single]

lemma recover_cycle {u v : A →₀ Raw X} (e : ∀ a, boundary X (u a) = v a) :
    pos X A (recover X A u) = recover X A v := by
  have t : v = Finsupp.mapRange.addMonoidHom (ι:=A) (boundary X) u := by
    ext a
    exact (e a).symm
  rw [t]
  clear e t
  induction u using Finsupp.induction with
  | zero => simp
  | single_add a z u _ _ ih =>
    rw [map_add,map_add,recover_single,pos_attach,map_add,map_add]
    have b : Finsupp.mapRange.addMonoidHom (ι:=A) (boundary X) (single a z) =
        single a (boundary X z) := Finsupp.mapRange_single (hf:=map_zero _)
    rw [b,recover_single,ih]

end FiniteOrderTools.Paths.Pos
