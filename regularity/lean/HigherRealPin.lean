import Mathlib.LinearAlgebra.Pi
import HigherRealField

/-! The pinned subalgebra as a split module of polynomial fields, and
its split linear marker encoding by a single polynomial per field. -/

noncomputable section
namespace HaefligerThurston.Pinned
open MvPolynomial Module

variable {R A : Type} [CommRing A]

def pinned (R : Type) (t : A) : Submodule A (Vec R A) where
  carrier := {f | ∀ a, atTime (0:A) (f a) = 0 ∧ atOrigin t (f a) = 0}
  zero_mem' := by intro a;simp
  add_mem' := by intro f g hf hg a;simp [(hf a).1,(hf a).2,(hg a).1,(hg a).2]
  smul_mem' := by intro s f hf a;simp [(hf a).1,(hf a).2]

abbrev K (R : Type) (t : A) := ↥(pinned R t)

variable {t : A}

lemma K.time (f : K R t) (a : R) : atTime (0:A) (f.val a) = 0 := (f.property a).1
lemma K.origin (f : K R t) (a : R) : atOrigin t (f.val a) = 0 := (f.property a).2

lemma bracket_mem [Fintype R] (f g : K R t) : br f.val g.val ∈ pinned R t := by
  intro a
  simp only [br,transport,map_sub,map_sum,map_mul,K.time,K.origin,zero_mul,
    Finset.sum_const_zero,sub_zero,and_self]

instance [Fintype R] : LieRing (K R t) where
  bracket f g := ⟨br f.val g.val,bracket_mem f g⟩
  add_lie _ _ _ := Subtype.ext (add_br _ _ _)
  lie_add _ _ _ := Subtype.ext (br_add _ _ _)
  lie_self f := Subtype.ext (show br f.val f.val = 0 from funext fun _ => sub_self _)
  leibniz_lie _ _ _ := Subtype.ext (br_jacobi _ _ _)

instance [Fintype R] : LieAlgebra A (K R t) where
  lie_smul _ _ _ := Subtype.ext (br_smul _ _ _)

lemma K.bracket [Fintype R] (f g : K R t) : (⁅f,g⁆ : K R t).val = br f.val g.val := rfl

lemma atTime_rename (t : A) (p : MvPolynomial R A) :
    atTime t (rename some p) = p := by
  have he : (atTime t).comp (rename some) = AlgHom.id A (MvPolynomial R A) := by
    ext a
    simp [atTime]
  exact DFunLike.congr_fun he p

def positive : Scalar R A →ₗ[A] Scalar R A :=
  LinearMap.id - (rename some).toLinearMap.comp (atTime 0).toLinearMap

lemma positive_apply (p : Scalar R A) :
    positive p = p - rename some (atTime 0 p) := rfl

lemma positive_time (p : Scalar R A) : atTime 0 (positive p) = 0 := by
  rw [positive_apply,map_sub,atTime_rename,sub_self]

def pinScalar (t : Aˣ) : Scalar R A →ₗ[A] Scalar R A :=
  positive - ((atOrigin (t:A)).toLinearMap.comp positive).smulRight
    (C (↑t⁻¹ : A) * X none)

lemma pinScalar_apply (t : Aˣ) (p : Scalar R A) :
    pinScalar t p = positive p - atOrigin (t:A) (positive p) • (C (↑t⁻¹ : A) * X none) := rfl

lemma pinned_value (t : Aˣ) (p : Scalar R A) :
    atTime 0 (pinScalar t p) = 0 ∧ atOrigin (t:A) (pinScalar t p) = 0 := by
  rw [pinScalar_apply,map_sub,map_smul,positive_time,map_sub,map_smul]
  simp [atTime,atOrigin]

lemma pinScalar_fixed (t : Aˣ) (p : Scalar R A)
    (ht : atTime 0 p = 0) (ho : atOrigin (t:A) p = 0) :
    pinScalar t p = p := by
  simp [pinScalar_apply,positive_apply,ht,ho]

def pin (t : Aˣ) : Vec R A →ₗ[A] K R (t:A) :=
  (LinearMap.pi fun a => (pinScalar t).comp (LinearMap.proj a)).codRestrict
    (pinned R (t:A)) (fun f a => pinned_value t (f a))

lemma pin_fixed (t : Aˣ) (f : K R (t:A)) : pin t f.val = f :=
  Subtype.ext (funext fun a => pinScalar_fixed t _ (f.time a) (f.origin a))

abbrev FieldPoly (R A : Type) [CommRing A] := MvPolynomial (Option R ⊕ R) A

variable [Fintype R]

def mark (t : A) : K R t →ₗ[A] FieldPoly R A where
  toFun f := ∑ a, rename Sum.inl (f.val a) * X (.inr a)
  map_add' f g := by simp [add_mul,Finset.sum_add_distrib]
  map_smul' r f := by simp [Finset.smul_sum]

lemma mark_apply (f : K R t) :
    mark t f = ∑ a, rename Sum.inl (f.val a) * X (.inr a) := rfl

variable [DecidableEq R]

def readAt (a : R) : FieldPoly R A →ₐ[A] Scalar R A :=
  aeval (Sum.elim X (fun b => if a=b then 1 else 0))

omit [Fintype R] in
lemma read_rename (a : R) (p : Scalar R A) : readAt a (rename Sum.inl p) = p := by
  have he : (readAt a).comp (rename Sum.inl) = AlgHom.id A (Scalar R A) := by
    ext x;simp [readAt]
  exact DFunLike.congr_fun he p

lemma read_mark (a : R) (f : K R t) : readAt a (mark t f) = f.val a := by
  rw [mark_apply,map_sum]
  simp only [map_mul,read_rename]
  simp [readAt,mul_ite]

def unmark (t : Aˣ) : FieldPoly R A →ₗ[A] K R (t:A) :=
  (pin t).comp (LinearMap.pi fun a => (readAt a).toLinearMap)

lemma unmark_mark (t : Aˣ) (f : K R (t:A)) : unmark t (mark (t:A) f) = f := by
  have h : (LinearMap.pi fun a => (readAt a).toLinearMap) (mark (t:A) f) = f.val :=
    funext fun a => read_mark a f
  rw [unmark,LinearMap.comp_apply,h,pin_fixed]

end HaefligerThurston.Pinned
