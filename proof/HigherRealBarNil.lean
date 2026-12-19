import HigherRealBarAbelian
import Mathlib.GroupTheory.Nilpotent

/-!
# Acyclicity with bounded-exponent coefficients

The group only needs unique divisibility for the specified exponent.
This passes to the center and quotient by the center, including in the
absence of any finite generation assumption.
-/

noncomputable section
namespace HaefligerThurston.Homogeneous
open Subgroup

variable {G A : Type} [Group G] [AddCommGroup A] {m n : ℕ}

lemma UniquePower.central (h : UniquePower G m) {x : G} (hx : x^m ∈ center G) :
    x ∈ center G := by
  apply mem_center_iff.mpr
  intro g
  have he : MulAut.conj g x = x := by
    apply h.1
    change (MulAut.conj g x)^m = x^m
    rw [← map_pow,MulAut.conj_apply,mem_center_iff.mp hx g,mul_inv_cancel_right]
  exact mul_inv_eq_iff_eq_mul.mp he

lemma UniquePower.center (h : UniquePower G m) : UniquePower (Subgroup.center G) m := by
  constructor
  · intro x y hxy
    exact Subtype.ext (h.1 (congrArg (fun z : Subgroup.center G => (z : G)) hxy))
  · intro x
    obtain ⟨y,hy⟩ := h.2 x.val
    change y^m = x.val at hy
    exact ⟨⟨y,h.central (hy.symm ▸ x.property)⟩, Subtype.ext hy⟩

lemma UniquePower.quotient (h : UniquePower G m) :
    UniquePower (G ⧸ Subgroup.center G) m := by
  constructor
  · intro x y hxy
    obtain ⟨a,rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨b,rfl⟩ := QuotientGroup.mk_surjective y
    change (a : G ⧸ Subgroup.center G)^m = (b : G ⧸ Subgroup.center G)^m at hxy
    rw [← QuotientGroup.mk_pow, ← QuotientGroup.mk_pow,QuotientGroup.eq_iff_div_mem] at hxy
    obtain ⟨z,hz⟩ := h.2 (a^m/b^m)
    change z^m = a^m/b^m at hz
    have hc : z ∈ Subgroup.center G := h.central (hz.symm ▸ hxy)
    have he : z * b = a := by
      apply h.1
      change (z*b)^m = a^m
      have comm : Commute z b := (mem_center_iff.mp hc b).symm
      rw [comm.mul_pow,hz,div_mul_cancel]
    rw [QuotientGroup.eq_iff_div_mem,← he,mul_div_cancel_right]
    exact hc
  · intro x
    obtain ⟨a,rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨b,rfl⟩ := h.2 a
    exact ⟨(b : G ⧸ Subgroup.center G),(QuotientGroup.mk_pow _ b m).symm⟩

def quotient (K : Subgroup G) [K.Normal] : Extension K G (G ⧸ K) where
  j := K.subtype
  p := QuotientGroup.mk' K
  s := Function.surjInv (QuotientGroup.mk'_surjective K)
  inj := Subtype.val_injective
  ps := Function.surjInv_eq (QuotientGroup.mk'_surjective K)
  ker := fun g => (QuotientGroup.eq_one_iff _).trans
    ⟨fun h => ⟨⟨g,h⟩,rfl⟩,by rintro ⟨x,rfl⟩; exact x.property⟩

/-- Direct mod-m acyclicity, with unrestricted abelian m-torsion coefficients. -/
theorem nilpotent [Group.IsNilpotent G] (hG : UniquePower G m)
    (hA : Exponent A m) (hn : 0 < n) : Acyclic G A n := by
  revert hG
  apply Group.nilpotent_center_quotient_ind
    (P := fun G _ _ => UniquePower G m → Acyclic G A n) G
  · intro D _ _ _ f _ hc
    have he : TimesZero f = f := funext fun v => congrArg f (Subsingleton.elim _ _)
    rw [← he]
    exact zero_exact f hc
  · intro D _ _ ih hd
    apply Extension.acyclic (quotient (center D)) hn _ (ih hd.quotient)
    intro k hk _
    let _ : CommGroup (center D) :=
      { (inferInstance : Group (center D)) with
        mul_comm := fun x y => Subtype.ext (mem_center_iff.mp y.property x.val) }
    exact abelian hd.center hA hk

end HaefligerThurston.Homogeneous
