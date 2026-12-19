import SlitUnion

/-!
# Passing the central comparison to arbitrary directed support unions

Both cycles and proposed fillings are detected on actual finite lists.
The cutoff for a fixed finite list may be taken in one common stage.
-/

noncomputable section
namespace HaefligerThurston.ThinArray.Slit
open Tail Tail.Bar

variable {G J : Type} [Group G] [Nonempty J] {S : Subgroup G} {A : J → Subgroup G} {p : ℕ}

theorem top_directed (hd : Directed (· ≤ ·) A) (hu : ⨆ i, A i = ⊤)
    (h : ∀ i, Resolution S (A i) p) : Function.Bijective (rmap S.subtype p) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro z hz
    let i := Classical.arbitrary J
    let x := rmap (Subgroup.inclusion (h i).le) p z
    have e : rmap (A i).subtype p x = rmap (A i).subtype p 0 :=
      ((h i).to_ambient z).trans (hz.trans (map_zero _).symm)
    obtain ⟨k,ik,_,ek⟩ := Stages.equality hd hu _ _ e
    rw [map_zero] at ek
    apply (h i).compare.1
    apply ((h i).map_larger (h k) ik).1
    rw [map_zero,map_zero]
    exact ek
  intro z
  obtain ⟨i,x,rfl⟩ := Stages.represent hd hu z
  obtain ⟨w,rfl⟩ := (h i).compare.2 x
  exact ⟨w,((h i).to_ambient w).symm⟩

omit [Nonempty J] in
lemma inside_directed (hd : Directed (· ≤ ·) A) (B : Subgroup G) :
    Directed (· ≤ ·) (fun i => (A i).subgroupOf B) := by
  intro i j
  obtain ⟨k,hi,hj⟩ := hd i j
  exact ⟨k,Subgroup.subgroupOf_mono B hi,Subgroup.subgroupOf_mono B hj⟩

lemma inside_top (hd : Directed (· ≤ ·) A) :
    (⨆ i, (A i).subgroupOf (⨆ j, A j)) = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨i,hi⟩ := (Subgroup.mem_iSup_of_directed hd).mp x.property
  exact (le_iSup (fun i => (A i).subgroupOf (⨆ j, A j)) i) (show x ∈ (A i).subgroupOf _ from hi)

theorem Resolution.directed (hd : Directed (· ≤ ·) A) (h : ∀ i, Resolution S (A i) p) :
    Resolution S (⨆ i, A i) p := by
  let B := ⨆ i, A i
  have hs : S ≤ B := let i := Classical.arbitrary J; (h i).le.trans (le_iSup A i)
  have he := inside_directed hd B
  have hi (i) := (h i).restricted (le_iSup A i)
  have hl := Stages.lower he (inside_top hd) (fun i => (hi i).lower)
  have hv := top_directed he (inside_top hd) hi
  exact ⟨hs,hl,transfer_square (Subgroup.subgroupOfEquivOfLe hs) (MulEquiv.refl _)
    (MonoidHom.ext (fun _ => rfl)) hv⟩

lemma cover_list (hd : Directed (· ≤ ·) A) (s : List (⨆ i, A i : Subgroup G)) :
    ∃ i, ∀ x ∈ s, x.val ∈ A i := by
  induction s with
  | nil => exact ⟨Classical.arbitrary J,by simp⟩
  | cons x s ih =>
    obtain ⟨i,hi⟩ := ih
    obtain ⟨j,hj⟩ := (Subgroup.mem_iSup_of_directed hd).mp x.property
    obtain ⟨k,ik,jk⟩ := hd i j
    refine ⟨k,?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl|hy
    · exact jk hj
    exact ik (hi y hy)

theorem cutoff_directed (hd : Directed (· ≤ ·) A) (h : ∀ i, Discrete.Cutoff (A i)) :
    Discrete.Cutoff (⨆ i, A i) := by
  intro g s
  obtain ⟨i,hi⟩ := cover_list hd s
  let f : (⨆ i, A i : Subgroup G) → A i := fun x => Stages.retract (A i) x.val
  obtain ⟨k,hk⟩ := h i g (s.map f)
  refine ⟨⟨k.val,le_iSup A i k.property⟩,?_⟩
  intro x hx
  have e : (f x).val = x.val := Stages.retract_mem (hi x hx)
  have q := hk _ (List.mem_map_of_mem hx)
  rwa [e] at q

end HaefligerThurston.ThinArray.Slit
