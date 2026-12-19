import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.Group

/-!
# The common section in the discrete tail extension

O may be any subgroup on which p is injective. Every normal H contained
in O then yields a smaller extension with the very same kernel group.
The quotient section comes from the original section, not from a fresh
choice. No section in this file is required to be a homomorphism.
-/

namespace HaefligerThurston.Tail

noncomputable section

variable {E K Q E' Q' : Type} [Group E] [Group K] [Group Q] [Group E'] [Group Q']

structure LeftSection (p : E →* Q) (O : Subgroup E) where
  s : Q → E
  ps : ∀ x, p (s x) = x
  s_one : s 1 = 1
  equiv : ∀ o ∈ O, ∀ x, s (p o * x) = o * s x

namespace LeftSection

variable {p : E →* Q} {O : Subgroup E}

lemma injective_on (hd : Disjoint O p.ker) {a b : E} (ha : a ∈ O) (hb : b ∈ O)
    (h : p a = p b) : a = b := by
  apply mul_inv_eq_one.mp
  apply Subgroup.disjoint_def.mp hd (O.mul_mem ha (O.inv_mem hb))
  rw [MonoidHom.mem_ker,map_mul,map_inv,h,mul_inv_cancel]

/-- Use right cosets for the action by left multiplication. Adjust all
lifts by a common factor on the right to arrange the normalization. -/
theorem exists_section (hp : Function.Surjective p) (hd : Disjoint O p.ker) :
    Nonempty (LeftSection p O) := by
  let R := QuotientGroup.rightRel (O.map p)
  let r (x : Q) := (Quotient.mk R x).out
  have invariant (o : E) (ho : o ∈ O) (x : Q) : r (p o * x) = r x := by
    have e : Quotient.mk R x = Quotient.mk R (p o * x) := by
      apply Quotient.sound
      apply QuotientGroup.rightRel_apply.mpr
      rw [mul_inv_cancel_right]
      exact Subgroup.mem_map.mpr ⟨o,ho,rfl⟩
    exact congrArg Quotient.out e.symm
  have has (x : Q) : ∃ o ∈ O, p o = x * (r x)⁻¹ := by
    apply Subgroup.mem_map.mp
    exact QuotientGroup.rightRel_apply.mp (Quotient.mk_out (s := R) x)
  choose u hu eu using has
  have shift (o : E) (ho : o ∈ O) (x : Q) : u (p o * x) = o * u x := by
    apply injective_on hd (hu _) (O.mul_mem ho (hu _))
    rw [eu,invariant o ho,map_mul,eu,mul_assoc]
  let t (x : Q) := u x * Function.surjInv hp (r x)
  have pt (x : Q) : p (t x) = x := by
    unfold t
    rw [map_mul,Function.surjInv_eq hp,eu,inv_mul_cancel_right]
  refine ⟨⟨fun x => t x * (t 1)⁻¹, ?_, mul_inv_cancel _, ?_⟩⟩
  · intro x
    rw [map_mul,map_inv,pt,pt,inv_one,mul_one]
  · intro o ho x
    unfold t
    simp only [shift o ho,invariant o ho,mul_assoc]

def choose (hp : Function.Surjective p) (hd : Disjoint O p.ker) : LeftSection p O :=
  Classical.choice (exists_section hp hd)

/-- In particular the abstract assumptions apply to the quotient by a
chosen normal compact mark subgroup A. -/
def forQuotient (A O : Subgroup E) [A.Normal] (hd : Disjoint O A) :
    LeftSection (QuotientGroup.mk' A) O :=
  choose (QuotientGroup.mk'_surjective A) (by rwa [QuotientGroup.ker_mk'])

variable (S : LeftSection p O)

lemma disjoint (S : LeftSection p O) : Disjoint O p.ker := by
  apply Subgroup.disjoint_def.mpr
  intro x hx hx'
  have e := S.equiv x hx 1
  rw [MonoidHom.mem_ker.mp hx',one_mul,S.s_one,mul_one] at e
  exact e.symm

lemma surj (S : LeftSection p O) : Function.Surjective p := fun x => ⟨_, S.ps x⟩

lemma image_normal (S : LeftSection p O) (H : Subgroup E) [h : H.Normal] :
    (H.map p).Normal := h.map p S.surj

variable (H : Subgroup E) [H.Normal] [hn : (H.map p).Normal]

lemma compatible (x y : Q) (h : H ≤ O)
    (e : QuotientGroup.mk' (H.map p) x = QuotientGroup.mk' (H.map p) y) :
    QuotientGroup.mk' H (S.s x) = QuotientGroup.mk' H (S.s y) := by
  obtain ⟨o,ho,po⟩ := Subgroup.mem_map.mp (QuotientGroup.eq_iff_div_mem.mp e)
  have e' : p o * y = x := by rw [po,div_mul_cancel]
  rw [← e',S.equiv o (h ho),map_mul,
    show QuotientGroup.mk' H o = 1 from (QuotientGroup.eq_one_iff _).mpr ho,one_mul]

def descend (h : H ≤ O) : Q ⧸ H.map p → E ⧸ H :=
  Quotient.lift (fun x => QuotientGroup.mk' H (S.s x))
    (fun x y e => S.compatible H x y h (Quotient.sound e))

@[simp] theorem descend_mk (h : H ≤ O) (x : Q) :
    S.descend H h (QuotientGroup.mk' (H.map p) x) = QuotientGroup.mk' H (S.s x) :=
  rfl

end LeftSection

/-- A short exact sequence with a normalized set section. The inclusion
is kept explicit because the quotient charts must use literally the
same group K. -/
structure Chart (E K Q : Type) [Group E] [Group K] [Group Q] where
  i : K →* E
  p : E →* Q
  inj : Function.Injective i
  exactness : ∀ x, p x = 1 ↔ ∃ a, i a = x
  s : Q → E
  ps : ∀ q, p (s q) = q
  s_one : s 1 = 1

namespace LeftSection

variable {p : E →* Q} {O : Subgroup E} (S : LeftSection p O)

def chart : Chart E p.ker Q where
  i := p.ker.subtype
  p := p
  inj := Subtype.val_injective
  exactness x := by
    constructor
    · exact fun h => ⟨⟨x,h⟩,rfl⟩
    · rintro ⟨a,rfl⟩
      exact a.property
  s := S.s
  ps := S.ps
  s_one := S.s_one

variable (H : Subgroup E) [H.Normal] [hn : (H.map p).Normal]

def lowerMap (p : E →* Q) (H : Subgroup E) [H.Normal] [(H.map p).Normal] :
    E ⧸ H →* Q ⧸ H.map p :=
  QuotientGroup.map H (H.map p) p (fun x hx => Subgroup.mem_map.mpr ⟨x,hx,rfl⟩)

@[simp] lemma lowerMap_mk (p : E →* Q) (H : Subgroup E) [H.Normal] [(H.map p).Normal] (x : E) :
    lowerMap p H (QuotientGroup.mk' H x) = QuotientGroup.mk' (H.map p) (p x) := rfl

def lower (h : H ≤ O) : Chart (E ⧸ H) p.ker (Q ⧸ H.map p) where
  i := (QuotientGroup.mk' H).comp p.ker.subtype
  p := lowerMap p H
  inj := by
    intro a b e
    have e' : (a : E) / (b : E) ∈ H := QuotientGroup.eq_iff_div_mem.mp e
    apply Subtype.ext
    exact div_eq_one.mp (Subgroup.disjoint_def.mp S.disjoint (h e')
      (p.ker.div_mem a.property b.property))
  exactness x := by
    obtain ⟨y,rfl⟩ := QuotientGroup.mk'_surjective H x
    rw [lowerMap_mk,QuotientGroup.mk'_apply,QuotientGroup.eq_one_iff,Subgroup.mem_map]
    constructor
    · rintro ⟨o,ho,po⟩
      have a : o⁻¹ * y ∈ p.ker := by
        rw [MonoidHom.mem_ker,map_mul,map_inv,po,inv_mul_cancel]
      refine ⟨⟨_,a⟩,?_⟩
      change QuotientGroup.mk' H (o⁻¹ * y) = QuotientGroup.mk' H y
      rw [map_mul,map_inv,show QuotientGroup.mk' H o = 1 from
        (QuotientGroup.eq_one_iff _).mpr ho,inv_one,one_mul]
    · rintro ⟨a,e⟩
      refine ⟨y / (a : E), QuotientGroup.eq_iff_div_mem.mp e.symm,?_⟩
      rw [map_div,MonoidHom.mem_ker.mp a.property,div_one]
  s := S.descend H h
  ps := by
    intro x
    obtain ⟨y,rfl⟩ := QuotientGroup.mk'_surjective (H.map p) x
    rw [descend_mk,lowerMap_mk,S.ps]
  s_one := by
    rw [← map_one (QuotientGroup.mk' (H.map p)),descend_mk,S.s_one,map_one]

end LeftSection

end

end HaefligerThurston.Tail
