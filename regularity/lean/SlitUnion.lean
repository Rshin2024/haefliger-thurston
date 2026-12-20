import SlitTurnCore
import ThinArrayRestriction
import TailDirected

/-!
# A binary union with a common homology model

If two subgroups and their intersection have the same central model
by inclusion, so does their product. All calculations are over the
integers in the normalized tail complex.
-/

noncomputable section
namespace HaefligerThurston.ThinArray.Slit
open Tail Tail.Bar

variable {G : Type} [Group G] {S A B C : Subgroup G} {p : ℕ}

structure Resolution (S A : Subgroup G) (p : ℕ) : Prop where
  le : S ≤ A
  lower : Vanishes A p
  compare : Function.Bijective (rmap (Subgroup.inclusion le) p)

namespace Resolution

lemma restricted (h : Resolution S A p) (e : A ≤ C) :
    Resolution (S.subgroupOf C) (A.subgroupOf C) p := by
  refine ⟨Subgroup.subgroupOf_mono C h.le,subgroup_vanishing e h.lower,?_⟩
  exact transfer_square (Subgroup.subgroupOfEquivOfLe (h.le.trans e)).symm
    (Subgroup.subgroupOfEquivOfLe e).symm (MonoidHom.ext (fun _ => rfl)) h.compare

lemma to_ambient (h : Resolution S A p) (x : ReducedH S p) :
    rmap A.subtype p (rmap (Subgroup.inclusion h.le) p x) = rmap S.subtype p x := by
  rw [rmap_comp]
  rfl

lemma map_larger (h : Resolution S A p) (k : Resolution S B p) (e : A ≤ B) :
    Function.Bijective (rmap (Subgroup.inclusion e) p) := by
  have eq (x : ReducedH S p) :
      rmap (Subgroup.inclusion e) p (rmap (Subgroup.inclusion h.le) p x) =
        rmap (Subgroup.inclusion k.le) p x := by rw [rmap_comp];rfl
  constructor
  · intro u v h₀
    obtain ⟨x,rfl⟩ := h.compare.2 u
    obtain ⟨y,rfl⟩ := h.compare.2 v
    rw [eq,eq] at h₀
    rw [k.compare.1 h₀]
  intro z
  obtain ⟨x,rfl⟩ := k.compare.2 z
  exact ⟨_,eq x⟩

variable [A.Normal]

theorem at_top (h : Resolution S A p) (k : Resolution S B p)
    (l : Resolution S (A ⊓ B) p) (e : A ⊔ B = ⊤)
    (hp : 0 < p) (cut : Discrete.Cutoff A) :
    Function.Bijective (rmap S.subtype p) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    let u := rmap (Subgroup.inclusion h.le) p x
    have he : (u,0) ∈ (Union.overlap A B p).range := by
      rw [Union.overlap_eq_ker e h.lower l.lower hp cut]
      change rmap A.subtype p u + rmap B.subtype p 0 = 0
      rw [map_zero,add_zero]
      exact (h.to_ambient x).trans hx
    obtain ⟨y,hy⟩ := he
    have h₁ : rmap (Union.left A B) p y = u := congrArg Prod.fst hy
    have h₂ : -rmap (Union.right A B) p y = 0 := congrArg Prod.snd hy
    have h₃ : y = 0 := (l.map_larger k inf_le_right).1
      ((neg_eq_zero.mp h₂).trans (map_zero _).symm)
    apply h.compare.1
    rw [h₃,map_zero] at h₁
    exact h₁.symm.trans (map_zero _).symm
  intro z
  obtain ⟨⟨u,v⟩,rfl⟩ := Union.assembly_surj e h.lower l.lower hp z
  obtain ⟨x,rfl⟩ := h.compare.2 u
  obtain ⟨y,rfl⟩ := k.compare.2 v
  refine ⟨x+y,?_⟩
  change rmap S.subtype p (x+y) = rmap A.subtype p (rmap (Subgroup.inclusion h.le) p x) +
    rmap B.subtype p (rmap (Subgroup.inclusion k.le) p y)
  rw [map_add,h.to_ambient,k.to_ambient]

theorem union (h : Resolution S A p) (k : Resolution S B p)
    (l : Resolution S (A ⊓ B) p) (hp : 0 < p) (cut : Discrete.Cutoff A) :
    Resolution S (A ⊔ B) p := by
  let C := A ⊔ B
  have ha : A ≤ C := le_sup_left
  have hb : B ≤ C := le_sup_right
  have hs := h.le.trans ha
  have e : A.subgroupOf C ⊔ B.subgroupOf C = ⊤ := by
    rw [← Subgroup.subgroupOf_sup ha hb]
    exact C.subgroupOf_self
  have hm : Resolution (S.subgroupOf C) (A.subgroupOf C ⊓ B.subgroupOf C) p :=
    l.restricted (inf_le_left.trans ha)
  have hd := Union.lower e (h.restricted ha).lower (k.restricted hb).lower hm.lower
  have hv := (h.restricted ha).at_top (k.restricted hb) hm e hp (restrict_cutoff ha cut)
  refine ⟨hs,hd,?_⟩
  exact transfer_square (Subgroup.subgroupOfEquivOfLe hs) (MulEquiv.refl _)
    (MonoidHom.ext (fun _ => rfl)) hv

end Resolution
end HaefligerThurston.ThinArray.Slit
