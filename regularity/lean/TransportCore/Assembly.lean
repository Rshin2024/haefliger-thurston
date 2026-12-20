import FiniteDirect.Refinement
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Degreewise integral homology used for assembly

Only homogeneous chains enter the arguments. Having an ambient group
for all degrees lets us use genuine restrictions on the allowed chains.
The differential need only square to zero on those chains.
-/

namespace FiniteOrderTools.Assembly
noncomputable section

variable {A B C T : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
  [AddCommGroup T]

structure Complex (A : Type) [AddCommGroup A] where
  chain : ℕ → AddSubgroup A
  d : A →+ A
  down : ∀ n, ∀ x ∈ chain (n+1), d x ∈ chain n
  sq : ∀ n, ∀ x ∈ chain (n+1), d (d x) = 0

namespace Complex

variable (X : Complex A) (n : ℕ)

def cycles := X.chain n ⊓ X.d.ker

def bounds := (X.chain (n+1)).map X.d

def rel := (X.bounds n).comap (X.cycles n).subtype

abbrev H := X.cycles n ⧸ X.rel n

def cls : X.cycles n →+ X.H n := QuotientAddGroup.mk' _

lemma cls_surj : Function.Surjective (X.cls n) :=
  QuotientAddGroup.mk'_surjective _

lemma cycle {x : A} : x ∈ X.cycles n ↔ x ∈ X.chain n ∧ X.d x = 0 := Iff.rfl

lemma boundary {x : A} : x ∈ X.bounds n ↔ ∃ v ∈ X.chain (n+1), X.d v = x := Iff.rfl

lemma bounds_le : X.bounds n ≤ X.cycles n := by
  rintro x ⟨v,hv,rfl⟩
  exact ⟨X.down n _ hv, X.sq n _ hv⟩

lemma cls_zero (x : X.cycles n) : X.cls n x = 0 ↔ (x : A) ∈ X.bounds n := by
  change QuotientAddGroup.mk' (X.rel n) x = 0 ↔ _
  rw [QuotientAddGroup.mk'_apply,QuotientAddGroup.eq_zero_iff]
  rfl

lemma cls_eq (x y : X.cycles n) : X.cls n x = X.cls n y ↔
    (x : A) - (y : A) ∈ X.bounds n := by
  rw [← sub_eq_zero,← map_sub,X.cls_zero]
  rfl

lemma vanishes : Subsingleton (X.H n) ↔ X.cycles n ≤ X.bounds n := by
  constructor
  · intro h x hx
    exact (X.cls_zero n ⟨x,hx⟩).mp (h.elim _ _)
  · intro h
    have e (x : X.H n) : x = 0 := by
      obtain ⟨z,rfl⟩ := X.cls_surj n x
      exact (X.cls_zero n z).mpr (h z.property)
    exact ⟨fun x y => (e x).trans (e y).symm⟩

/-- Fill the actual chain, without choosing an additive contraction. -/
lemma fill (h : Subsingleton (X.H n)) {x : A} (hx : x ∈ X.chain n)
    (dx : X.d x = 0) : ∃ v ∈ X.chain (n+1), X.d v = x :=
  (X.vanishes n).mp h ⟨hx,dx⟩

/-- A cycle valuation which annihilates boundaries gives a genuine
homomorphism on the integral quotient. -/
def descend (f : X.cycles n →+ T)
    (h : ∀ z : X.cycles n, (z : A) ∈ X.bounds n → f z = 0) : X.H n →+ T :=
  QuotientAddGroup.lift _ f (fun z hz => h z hz)

@[simp] lemma descend_cls (f : X.cycles n →+ T)
    (h : ∀ z : X.cycles n, (z : A) ∈ X.bounds n → f z = 0)
    (z : X.cycles n) : X.descend n f h (X.cls n z) = f z := rfl

end Complex

/-- All equations involving the differential are on allowed chains. -/
structure ChainMap (X : Complex A) (Y : Complex B) where
  f : A →+ B
  grade : ∀ n, ∀ x ∈ X.chain n, f x ∈ Y.chain n
  commute : ∀ n, ∀ x ∈ X.chain n, Y.d (f x) = f (X.d x)

namespace ChainMap

variable {X : Complex A} {Y : Complex B} {Z : Complex C}
variable (F : ChainMap X Y) (n : ℕ)

lemma onCycles {x : A} (hx : x ∈ X.cycles n) : F.f x ∈ Y.cycles n := by
  obtain ⟨h,e⟩ := (X.cycle n).mp hx
  exact (Y.cycle n).mpr ⟨F.grade n x h, by rw [F.commute n x h,e,map_zero]⟩

def cyc : X.cycles n →+ Y.cycles n :=
  (F.f.comp (X.cycles n).subtype).codRestrict _ (fun x => F.onCycles n x.property)

lemma onBounds {x : A} (hx : x ∈ X.bounds n) : F.f x ∈ Y.bounds n := by
  obtain ⟨v,hv,rfl⟩ := hx
  exact ⟨_,F.grade _ _ hv,F.commute _ _ hv⟩

def map : X.H n →+ Y.H n :=
  QuotientAddGroup.map _ _ (F.cyc n) (fun _ hz => F.onBounds n hz)

@[simp] lemma map_cls (z : X.cycles n) : F.map n (X.cls n z) = Y.cls n (F.cyc n z) := rfl

lemma map_injective_iff : Function.Injective (F.map n) ↔
    ∀ x ∈ X.cycles n, F.f x ∈ Y.bounds n → x ∈ X.bounds n := by
  constructor
  · intro h x hx f
    apply (X.cls_zero n ⟨x,hx⟩).mp
    apply h
    rw [map_cls,map_zero,Y.cls_zero]
    exact f
  · intro h x y e
    obtain ⟨u,rfl⟩ := X.cls_surj n x
    obtain ⟨v,rfl⟩ := X.cls_surj n y
    rw [map_cls,map_cls,Y.cls_eq] at e
    apply (X.cls_eq n u v).mpr
    apply h _ ((X.cycles n).sub_mem u.property v.property)
    rw [map_sub]
    exact e

lemma map_surjective_iff : Function.Surjective (F.map n) ↔
    ∀ y ∈ Y.cycles n, ∃ x ∈ X.cycles n, F.f x - y ∈ Y.bounds n := by
  constructor
  · intro h y hy
    obtain ⟨w,hw⟩ := h (Y.cls n ⟨y,hy⟩)
    obtain ⟨v,rfl⟩ := X.cls_surj n w
    exact ⟨v,v.property,(Y.cls_eq n _ _).mp hw⟩
  · intro h y
    obtain ⟨w,rfl⟩ := Y.cls_surj n y
    obtain ⟨x,hx,e⟩ := h _ w.property
    exact ⟨X.cls n ⟨x,hx⟩,(Y.cls_eq n _ _).mpr e⟩

def comp (G : ChainMap Y Z) (F : ChainMap X Y) : ChainMap X Z where
  f := G.f.comp F.f
  grade n _ hx := G.grade n _ (F.grade n _ hx)
  commute n x hx := by
    simp only [AddMonoidHom.comp_apply,G.commute n _ (F.grade n _ hx),F.commute n _ hx]

lemma comp_map (G : ChainMap Y Z) (z : X.H n) : (G.comp F).map n z = G.map n (F.map n z) := by
  obtain ⟨x,rfl⟩ := X.cls_surj n z
  rfl

/-- The prism relation is needed only on the actual representatives
being compared, and the two output cycles may have different charts. -/
lemma compare_prism (G : ChainMap X Y) (a b : A →+ B)
    (ha : ∀ x ∈ X.chain n, a x ∈ Y.chain (n+1))
    (h : ∀ x ∈ X.chain n, F.f x - G.f x = Y.d (a x) + b (X.d x))
    (z : X.H n) : F.map n z = G.map n z := by
  obtain ⟨x,rfl⟩ := X.cls_surj n z
  obtain ⟨hx,dx⟩ := (X.cycle n).mp x.property
  rw [map_cls,map_cls,Y.cls_eq]
  refine ⟨a x,ha _ hx,?_⟩
  change Y.d (a x) = F.f x - G.f x
  rw [h _ hx,dx,map_zero,add_zero]

end ChainMap

end
end FiniteOrderTools.Assembly
