import SlitUniformSpectator

/-!
# Finite disjoint components in reduced integral homology

At the first potentially nonzero degree, inclusion of a product of
pairwise disjoint support groups is represented by the sum of the
separate inclusion maps. The comparison is natural under enlargement
of each component.
-/

noncomputable section
namespace HaefligerThurston.ThinArray.Slit.DisjointComponents
open Tail Tail.Bar

variable {G : Type} [Group G] {A B C D : Subgroup G} {p : ℕ}

lemma small (G : Type) [Group G] [Subsingleton G] (p : ℕ) : Vanishes G p := by
  intro n hn _ z hz _
  have h : push (1 : G →* G) z = 0 := grade_reduced hn hz
  have e : (1 : G →* G) = MonoidHom.id G := MonoidHom.ext fun _ => Subsingleton.elim _ _
  rw [e,push_id] at h
  exact ⟨0,AddSubgroup.zero_mem _,by rw [map_zero,h]⟩

lemma overlap_vanishes (hd : Disjoint A B) (p : ℕ) : Vanishes (A ⊓ B : Subgroup G) p := by
  have hs : Subsingleton (A ⊓ B : Subgroup G) := by
    refine ⟨?_⟩
    intro x y
    have h (z : (A ⊓ B : Subgroup G)) : z.val = 1 :=
      Subgroup.mem_bot.mp (disjoint_iff.mp hd ▸ z.property)
    exact Subtype.ext ((h x).trans (h y).symm)
  exact small _ p

def merge (A B : Subgroup G) (p : ℕ) :
    ReducedH A p × ReducedH B p →+ ReducedH (A ⊔ B : Subgroup G) p :=
  (rmap (Subgroup.inclusion (show A ≤ A ⊔ B from le_sup_left)) p).coprod
    (rmap (Subgroup.inclusion le_sup_right) p)

lemma block_top (A B : Subgroup G) :
    A.subgroupOf (A ⊔ B) ⊔ B.subgroupOf (A ⊔ B) = ⊤ :=
  codisjoint_iff.mp (Subgroup.codisjoint_subgroupOf_sup A B)

lemma block_disjoint (h : Disjoint A B) :
    Disjoint (A.subgroupOf (A ⊔ B)) (B.subgroupOf (A ⊔ B)) := by
  rw [disjoint_iff]
  apply le_bot_iff.mp
  intro x hx
  have he : x.val ∈ A ⊓ B := ⟨hx.1,hx.2⟩
  rw [disjoint_iff.mp h,Subgroup.mem_bot] at he
  exact Subgroup.mem_bot.mpr (Subtype.ext he)

variable [A.Normal]

theorem lower (h : Vanishes A p) (k : Vanishes B p) (e : Disjoint A B) :
    Vanishes (A ⊔ B : Subgroup G) p :=
  Union.lower (block_top A B) (subgroup_vanishing le_sup_left h)
    (subgroup_vanishing le_sup_right k) (overlap_vanishes (block_disjoint e) _)

theorem sum_top (he : A ⊔ B = ⊤) (e : Disjoint A B) (h : Vanishes A p)
    (hp : 0 < p) (cut : Discrete.Cutoff A) : Function.Bijective (Union.assembly A B p) := by
  have hl := overlap_vanishes e p
  refine ⟨?_,Union.assembly_surj he h hl hp⟩
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  have h₀ : x ∈ (Union.assembly A B p).ker := hx
  rw [← Union.overlap_eq_ker he h hl hp cut] at h₀
  obtain ⟨v,rfl⟩ := h₀
  have hs := (vanishes_iff _ _).mp (overlap_vanishes e (p+1)) p hp (Nat.lt_succ_self p)
  rw [hs.elim v 0,map_zero]

theorem merge_bijective (e : Disjoint A B) (h : Vanishes A p)
    (hp : 0 < p) (cut : Discrete.Cutoff A) : Function.Bijective (merge A B p) := by
  let L := (Subgroup.subgroupOfEquivOfLe (show A ≤ A ⊔ B from le_sup_left)).symm
  let R := (Subgroup.subgroupOfEquivOfLe (show B ≤ A ⊔ B from le_sup_right)).symm
  let F := Prod.map (rmap L.toMonoidHom p) (rmap R.toMonoidHom p)
  let W := Union.assembly (A.subgroupOf (A ⊔ B)) (B.subgroupOf (A ⊔ B)) p
  have he : ⇑(merge A B p) = W ∘ F := by
    funext z
    change _ = rmap _ p (rmap L.toMonoidHom p z.1) + rmap _ p (rmap R.toMonoidHom p z.2)
    rw [rmap_comp,rmap_comp]
    rfl
  rw [he]
  exact (sum_top (block_top A B) (block_disjoint e) (subgroup_vanishing le_sup_left h)
    hp (restrict_cutoff le_sup_left cut)).comp
    ((rmap_bijective L p).prodMap (rmap_bijective R p))


omit [A.Normal] in
lemma natural (i : A ≤ C) (j : B ≤ D) (x : ReducedH A p × ReducedH B p) :
    rmap (Subgroup.inclusion (sup_le_sup i j)) p (merge A B p x) =
      merge C D p (rmap (Subgroup.inclusion i) p x.1,rmap (Subgroup.inclusion j) p x.2) := by
  change rmap _ p (rmap _ p x.1 + rmap _ p x.2) =
    rmap _ p (rmap (Subgroup.inclusion i) p x.1) + rmap _ p (rmap (Subgroup.inclusion j) p x.2)
  rw [map_add,rmap_comp,rmap_comp,rmap_comp,rmap_comp]
  rfl

theorem transfer [C.Normal] (h : Resolution A C p) (k : Resolution B D p)
    (e : Disjoint C D) (hl : Vanishes A p) (hp : 0 < p)
    (cut : Discrete.Cutoff A) (cut' : Discrete.Cutoff C) : Resolution (A ⊔ B) (C ⊔ D) p := by
  refine ⟨sup_le_sup h.le k.le,lower h.lower k.lower e,?_⟩
  have h₀ := merge_bijective (e.mono h.le k.le) hl hp cut
  have h₁ := merge_bijective e h.lower hp cut'
  have q := h.compare.prodMap k.compare
  constructor
  · intro x y he
    obtain ⟨u,rfl⟩ := h₀.2 x
    obtain ⟨v,rfl⟩ := h₀.2 y
    rw [natural h.le k.le,natural h.le k.le] at he
    rw [q.1 (h₁.1 he)]
  intro z
  obtain ⟨x,rfl⟩ := h₁.2 z
  obtain ⟨y,rfl⟩ := q.2 x
  exact ⟨merge A B p y,natural h.le k.le y⟩

end HaefligerThurston.ThinArray.Slit.DisjointComponents
