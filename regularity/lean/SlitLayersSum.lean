import SlitLayers

/-!
# A finite family of disjoint cells sharing the same direction lists
-/

noncomputable section
namespace HaefligerThurston.ThinArray.Slit
open Rapid Filter Set Real Tail Tail.Bar

variable {I E J K : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {a : Weight I} {p : ℕ}

namespace Patch

def empty (a : Weight I) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] : Patch a E where
  area := {
    zone _ _ _ := ∅
    grow := fun {_ _} _ {_ _} _ _ _ => Set.Subset.rfl
    slack := fun _ _ _ => ⟨0,le_rfl,Eventually.of_forall
      (fun _ _ hx => False.elim hx)⟩ }
  localize := by
    intro w R hr
    have h : CostField w (fun _ => (0:E → ℝ)) := by
      refine ⟨fun _ => contDiff_const,fun n => ⟨_,Moderate.const _ (le_refl (0:ℝ)),?_⟩⟩
      exact fun _ z => vanished (Eventually.of_forall (fun _ => rfl)) _
    exact ⟨0,_,le_rfl,h,Eventually.of_forall fun _ =>
      ⟨fun _ hx => False.elim hx,fun _ _ => rfl,0,fun _ hx => False.elim hx⟩⟩
  grow := fun _ _ _ _ _ _ _ _ => Set.Subset.rfl

lemma empty_mark (a : Weight I) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    (empty a E).mark = ⊥ := by
  have h : Disjoint (empty a E).mark (empty a E).mark :=
    Region.mark_disjoint (fun _ _ _ => Eventually.of_forall fun _ => disjoint_empty _)
  simpa only [disjoint_iff,inf_idem] using h

end Patch

namespace Layers

def empty (a : Weight I) (E J : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Layers a E J := ⟨fun _ => Patch.empty a E,fun _ => Patch.Smaller.refl _⟩

lemma empty_resolves (a : Weight I) (E J : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : ℕ) : (empty a E J).Resolves p := by
  intro s
  change Resolution (Patch.empty a E).mark (Patch.empty a E).mark p
  rw [Patch.empty_mark]
  refine ⟨le_rfl,DisjointComponents.small _ _,?_⟩
  exact rmap_bijective (MulEquiv.refl _) p

variable (F : K → Layers a E J)

def collect : List K → Layers a E J
  | [] => empty a E J
  | k::s => (F k).join (collect s)

lemma collect_zone (l : List K) (s : Finset J) (w : Witness a) (R : ℝ) (i : I) (x : E) :
    x ∈ ((collect F l).patch s).area.zone w R i ↔
      ∃ k ∈ l, x ∈ ((F k).patch s).area.zone w R i := by
  induction l with
  | nil => simp [collect,empty,Patch.empty]
  | cons k l ih =>
    change x ∈ ((F k).patch s).area.zone w R i ∪ ((collect F l).patch s).area.zone w R i ↔ _
    rw [mem_union,ih]
    simp only [List.mem_cons]
    exact ⟨fun h => h.elim (fun he => ⟨k,Or.inl rfl,he⟩)
      (fun ⟨j,hj,he⟩ => ⟨j,Or.inr hj,he⟩),fun ⟨j,hj,he⟩ =>
        hj.elim (fun eq => Or.inl (eq ▸ he)) (fun h => Or.inr ⟨_,h,he⟩)⟩

def Apart : Prop :=
  ∀ k l, k ≠ l → ∀ (s : Finset J) (w : Witness a) (R : ℝ), 0 ≤ R → ∀ i,
    Disjoint (((F k).patch s).area.zone w R i) (((F l).patch s).area.zone w R i)

variable [FiniteDimensional ℝ E]

theorem collect_resolves (h : Apart F) (hp : 0 < p) (k : ∀ j, (F j).Resolves p)
    (l : List K) (hl : l.Nodup) : (collect F l).Resolves p := by
  induction l with
  | nil => exact empty_resolves a E J p
  | cons t l ih =>
    obtain ⟨ht,h₀⟩ := List.nodup_cons.mp hl
    rw [collect]
    apply (k t).join (ih h₀) _ hp
    apply separate_of_zone
    intro s w R hr
    refine Eventually.of_forall fun i => disjoint_left.mpr ?_
    intro x hx hy
    obtain ⟨j,hj,he⟩ := (collect_zone F l _ _ _ _ _).mp hy
    exact disjoint_left.mp (h t j (fun e => ht (e.symm ▸ hj)) s w R hr i) hx he

variable [Fintype K]

def total := collect F (Finset.univ : Finset K).toList

omit [FiniteDimensional ℝ E] in
lemma total_zone (s : Finset J) (w : Witness a) (R : ℝ) (i : I) (x : E) :
    x ∈ ((total F).patch s).area.zone w R i ↔
      ∃ k, x ∈ ((F k).patch s).area.zone w R i := by
  simp [total,collect_zone]

theorem total_resolves (h : Apart F) (hp : 0 < p) (k : ∀ j, (F j).Resolves p) :
    (total F).Resolves p :=
  collect_resolves F h hp k _ (Finset.nodup_toList _)

end Layers
end HaefligerThurston.ThinArray.Slit
