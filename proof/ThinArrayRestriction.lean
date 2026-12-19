import ThinArrayBandComparison
import TailPushout

/-!
# Restricting the ambient group to allowable backgrounds

The compact subgroup stays unchanged when the ambient subgroup contains
all compact marks. The finite cutoff condition and the selected-sheet
disjointness are inherited automatically.
-/

noncomputable section
namespace HaefligerThurston.ThinArray
open Tail Tail.Bar

variable {G J : Type} [Group G] {A B : Subgroup G} {H : J → Subgroup G} {n p : ℕ}

lemma restrict_cutoff (e : A ≤ B) (h : Discrete.Cutoff A) :
    Discrete.Cutoff (A.subgroupOf B) := by
  let j := Subgroup.subgroupOfEquivOfLe e
  intro g l
  obtain ⟨k,hk⟩ := h g.val (l.map j)
  refine ⟨j.symm k,?_⟩
  intro u hu
  apply Subtype.ext
  exact hk _ (List.mem_map_of_mem hu)

lemma restrict_disjoint (B : Subgroup G) (hd : Disjoint (⨆ j, H j) A) :
    Disjoint (⨆ j, (H j).subgroupOf B) (A.subgroupOf B) := by
  have he : (⨆ j, (H j).subgroupOf B) ≤ (⨆ j, H j).subgroupOf B :=
    iSup_le (fun j => Subgroup.subgroupOf_mono B (le_iSup H j))
  apply Disjoint.mono_left he
  rw [disjoint_iff] at hd ⊢
  apply le_bot_iff.mp
  intro x hx
  have h : x.val ∈ (⨆ j, H j) ⊓ A := ⟨hx.1,hx.2⟩
  rw [hd,Subgroup.mem_bot] at h
  exact Subgroup.mem_bot.mpr (Subtype.ext h)

lemma subgroup_vanishing (e : A ≤ B) (h : Vanishes A p) :
    Vanishes (A.subgroupOf B) p :=
  transfer_vanishing (Subgroup.subgroupOfEquivOfLe e).symm h

theorem restrict_selected [A.Normal] [∀ j, (H j).Normal] (e : A ≤ B)
    (hd : Disjoint (⨆ j, H j) A) (hp : 0 < p) (h : Vanishes A p) (j : J) (hn : n ≤ p) :
    Subsingleton (Homology (Discrete.selected (A.subgroupOf B)
      (fun j => (H j).subgroupOf B)) n) :=
  Discrete.selected_vanishes _ _ (restrict_disjoint B hd) hp
    ((vanishes_iff _ _).mp (subgroup_vanishing e h)) j hn

theorem restrict_comparison [A.Normal] (e : A ≤ B) (hc : Discrete.Cutoff A)
    (hp : 0 < p) (h : Vanishes A p) (hn : n ≤ p) :
    Function.Bijective (Discrete.inclusion (A.subgroupOf B) n) :=
  Discrete.inclusion_bijective _ hp ((vanishes_iff _ _).mp (subgroup_vanishing e h))
    (restrict_cutoff e hc) hn

end HaefligerThurston.ThinArray
