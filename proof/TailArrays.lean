import TailAction
import Mathlib.Order.Filter.Cofinite
import Mathlib.Order.Filter.Germ.Basic
import Mathlib.GroupTheory.Perm.Basic

/-!
# Pointwise support tests on an actual cofinite quotient of arrays

A slot is a permutation of X, and E may be any subgroup of the group of
these arrays modulo equality off a finite set. Every agreement hypothesis
below is on a whole slot after the discard. The discard is never allowed
to depend on the spatial point.
-/

namespace HaefligerThurston.Tail.Arrays

open Filter Bar

noncomputable section

abbrev GroupOf (I X : Type) := Germ (cofinite : Filter I) (Equiv.Perm X)

variable {I X J : Type}

lemma has_rep (g : GroupOf I X) : ∃ f : I → Equiv.Perm X, (f : GroupOf I X) = g :=
  Germ.inductionOn g (fun f => ⟨f,rfl⟩)

def rep (g : GroupOf I X) : I → Equiv.Perm X := Classical.choose (has_rep g)

lemma rep_spec (g : GroupOf I X) : (rep g : GroupOf I X) = g := Classical.choose_spec (has_rep g)

lemma rep_mul (g k : GroupOf I X) : ∀ᶠ i in cofinite, rep (g*k) i = rep g i * rep k i := by
  change rep (g*k) =ᶠ[cofinite] rep g * rep k
  rw [← Germ.coe_eq,Germ.coe_mul,rep_spec,rep_spec,rep_spec]

lemma rep_one (I X : Type) : ∀ᶠ i in cofinite, rep (1 : GroupOf I X) i = 1 := by
  change rep (1 : GroupOf I X) =ᶠ[cofinite] 1
  rw [← Germ.coe_eq,Germ.coe_one,rep_spec]

lemma rep_conj (g a : GroupOf I X) :
    ∀ᶠ i in cofinite, rep (g*a*g⁻¹) i = rep g i * rep a i * (rep g i)⁻¹ := by
  change rep (g*a*g⁻¹) =ᶠ[cofinite] rep g * rep a * (rep g)⁻¹
  rw [← Germ.coe_eq,Germ.coe_mul,Germ.coe_mul,Germ.coe_inv,rep_spec,rep_spec,rep_spec]

lemma ext_rep {g k : GroupOf I X} (h : ∀ᶠ i in cofinite, rep g i = rep k i) : g = k := by
  have e : (rep g : GroupOf I X) = rep k := Germ.coe_eq.mpr h
  rwa [rep_spec,rep_spec] at e

variable {E : Subgroup (GroupOf I X)} (A : Subgroup E) (H : J → Subgroup E)

def atSlot (a : E) : I → Equiv.Perm X := rep a.val

def Inside (U : J → I → Set X) : Prop :=
  ∀ a ∈ A, ∀ j, ∀ᶠ i in cofinite, ∀ x : X, atSlot a i x ≠ x → x ∈ U j i

def Fixes (U : J → I → Set X) : Prop :=
  ∀ j, ∀ g ∈ H j, ∀ᶠ i in cofinite, ∀ x ∈ U j i, atSlot g i x = x

def LocalAgreement : Prop :=
  ∀ g : E, ∀ xs : List A, ∃ k : A, ∀ a ∈ xs, ∀ᶠ i in cofinite, ∀ x : X,
    atSlot (a : E) i x ≠ x → atSlot g i x = atSlot (k : E) i x

/-- The products in the generated group use only finitely many factors.
Even the discards for the sheet conditions may depend on j. -/
theorem disjoint (U : J → I → Set X) (hu : Inside A U) (hf : Fixes H U) :
    Disjoint (⨆ j, H j) A := by
  apply Subgroup.disjoint_def.mpr
  intro a ho ha
  have h : ∀ᶠ i in cofinite, ∀ x : X, atSlot a i x ≠ x → atSlot a i x = x := by
    apply Subgroup.iSup_induction H
      (C := fun t => ∀ᶠ i in cofinite, ∀ x : X, atSlot a i x ≠ x → atSlot t i x = x) ho
    · intro j g hg
      exact ((hu a ha j).and (hf j g hg)).mono (fun i e x hx => e.2 x (e.1 x hx))
    · exact (rep_one I X).mono (fun i e x _ => by
        change rep 1 i x = x
        rw [e,Equiv.Perm.one_apply])
    · intro g k gh kh
      refine (((rep_mul g.val k.val).and gh).and kh).mono ?_
      intro i e x hx
      have m : atSlot (g*k) i = atSlot g i * atSlot k i := e.1.1
      rw [m,Equiv.Perm.mul_apply,e.2 x hx,e.1.2 x hx]
  apply Subtype.ext
  apply ext_rep
  refine (h.and (rep_one I X)).mono ?_
  intro i e
  change atSlot a i = rep (1 : GroupOf I X) i
  rw [e.2]
  apply Equiv.ext
  intro x
  exact Classical.byContradiction (fun ne => ne (e.1 x ne))

theorem cutoff (h : LocalAgreement A) : Discrete.Cutoff A := by
  intro g xs
  obtain ⟨k,hk⟩ := h g xs
  refine ⟨k,fun a ha => ?_⟩
  apply Subtype.ext
  apply ext_rep
  refine (((rep_conj g.val a.val.val).and (rep_conj k.val.val a.val.val)).and (hk a ha)).mono ?_
  intro i e
  change rep (g.val * a.val.val * g.val⁻¹) i = rep (k.val.val * a.val.val * k.val.val⁻¹) i
  rw [e.1.1,e.1.2]
  exact Action.conjugate_of_agreement (X := X) e.2

variable [A.Normal] [∀ j, (H j).Normal] {p n : ℕ}

theorem selected (U : J → I → Set X) (hu : Inside A U) (hf : Fixes H U) (hp : 0 < p)
    (ha : ∀ m, 0 < m → m < p → Subsingleton (Homology (reduced A) m))
    (j : J) (hn : n ≤ p) : Subsingleton (Homology (Discrete.selected A H) n) :=
  Discrete.selected_vanishes A H (disjoint A H U hu hf) hp ha j hn

theorem inclusion_bijective (h : LocalAgreement A) (hp : 0 < p)
    (ha : ∀ m, 0 < m → m < p → Subsingleton (Homology (reduced A) m))
    (hn : n ≤ p) : Function.Bijective (Discrete.inclusion A n) :=
  Discrete.inclusion_bijective A hp ha (cutoff A h) hn

end

end HaefligerThurston.Tail.Arrays
