import FiniteSlotConvex

/-!
# A compact field on a disjoint union splits into two compact fields
-/

noncomputable section
namespace HaefligerThurston.FiniteSlot.Interior
open Set
open Placement.Linear (Model)
open Placement.Linear.Model
open AffinePlot (Point corner)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n : ℕ} {U V : Set E} {x y : Plot E n}

omit [NormedSpace ℝ E] in
lemma edge_inside (hv : IsOpen V) (d : Disjoint U V) :
    (U ∪ V) ∩ closure U ⊆ U := by
  rintro z ⟨hz,he⟩
  rcases hz with hz|hz
  · exact hz
  obtain ⟨w,hv',hu⟩ := mem_closure_iff.mp he V hv hz
  exact (disjoint_left.mp d hu hv').elim

lemma as_gap (h : Inner (U ∪ V) x) (hv : IsOpen V) (d : Disjoint U V) :
    Gap U x := by
  obtain ⟨K,hk,e,q⟩ := h
  refine ⟨_,hk.inter_right (isClosed_closure (s:=U)),
    (inter_subset_inter e (Subset.refl _)).trans (edge_inside hv d),?_⟩
  intro t z hz he
  exact q t z (fun e => he ⟨e,subset_closure hz⟩)

lemma exterior (h : Inner V y) (d : Disjoint U V) : Outer U y :=
  fun t z hz => h.outer t z (disjoint_left.mp d hz)

lemma gluing (h : Inner U x) (k : Inner V y) : Inner (U ∪ V) (join x y) := by
  obtain ⟨K,hk,e,q⟩ := h
  obtain ⟨L,hl,f,t⟩ := k
  refine ⟨_,hk.union hl,union_subset_union e f,?_⟩
  intro s z hz
  change x.val s (y.val s z) = z
  rw [t _ _ (fun h => hz (Or.inr h)),q _ _ (fun h => hz (Or.inl h))]

variable [FiniteDimensional ℝ E]

lemma second_inner (h : Inner (U ∪ V) x) (hu : IsOpen U) (hv : IsOpen V) (d : Disjoint U V) :
    Inner V ((as_gap h hv d).second hu) := by
  obtain ⟨K,hk,e,q⟩ := show Inner (U ∪ V) x from h
  refine ⟨_,hk.inter_right (isClosed_closure (s:=V)),?_,?_⟩
  · rw [union_comm] at e
    exact (inter_subset_inter e (Subset.refl _)).trans (edge_inside hu d.symm)
  intro t z hz
  by_cases ha : z ∈ U
  · exact (as_gap h hv d).outer hu t z ha
  rw [(as_gap h hv d).second_out hu t ha]
  exact q _ _ (fun he => hz ⟨he,subset_closure ((e he).resolve_left ha)⟩)

def union (hu : IsOpen U) (hv : IsOpen V) (d : Disjoint U V) :
    Product (space U) (space V) (space (U ∪ V)) where
  mix := {
    pair x y := ⟨_,gluing x.property y.property⟩
    based _ := Subtype.ext (Plot.ext (fun _ => one_mul _))
    natural x y v := Subtype.ext (join_pull x.property (exterior y.property d) (corner ∘ v)) }
  first := {
    f x := ⟨_,(as_gap x.property hv d).inner hu⟩
    based := by
      intro n
      apply Subtype.ext
      exact Gap.first_join (inner_base _) (outer_base _) hu
    pull x v := Subtype.ext ((as_gap x.property hv d).first_pull hu (corner ∘ v)) }
  second := {
    f x := ⟨_,second_inner x.property hu hv d⟩
    based := by
      intro n
      apply Subtype.ext
      exact Gap.second_join (inner_base _) (outer_base _) hu
    pull x v := Subtype.ext ((as_gap x.property hv d).second_pull hu (corner ∘ v)) }
  reconstruct x := Subtype.ext ((as_gap x.property hv d).reconstruct hu)
  proj₁ x y := Subtype.ext (Gap.first_join x.property (exterior y.property d) hu)
  proj₂ x y := Subtype.ext (Gap.second_join x.property (exterior y.property d) hu)

end HaefligerThurston.FiniteSlot.Interior
