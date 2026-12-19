import ThinArrayRegion

/-!
# Unions, intersections and disjointness of actual tail support groups

Two support conditions can use the slower witness and the larger
radius. Their intersection becomes the intersection of the tail
subgroups. A separate cutoff argument will handle the union.
-/

noncomputable section
namespace HaefligerThurston.ThinArray.Region
open Filter Set Real Metric

variable {I E : Type} [NormedAddCommGroup E] {a : Weight I}
  {U V : Region a E} {w : Witness a} {x : I → Equiv.Perm E}

def union (U V : Region a E) : Region a E where
  zone w R i := U.zone w R i ∪ V.zone w R i
  grow := by intro w v e R S hr hs i; exact union_subset_union (U.grow e hr hs i) (V.grow e hr hs i)
  slack w R hr := by
    obtain ⟨S,hs,hS⟩ := U.slack w R hr
    obtain ⟨T,ht,hT⟩ := V.slack w R hr
    refine ⟨max S T,hs.trans (le_max_left ..),?_⟩
    filter_upwards [hS,hT] with i hi hj
    intro p hp q h
    rcases hp with h'|h'
    · exact Or.inl (U.grow le_rfl hs (le_max_left ..) _ (hi p h' q h))
    · exact Or.inr (V.grow le_rfl ht (le_max_right ..) _ (hj p h' q h))

def inter (U V : Region a E) : Region a E where
  zone w R i := U.zone w R i ∩ V.zone w R i
  grow := by intro w v e R S hr hs i; exact inter_subset_inter (U.grow e hr hs i) (V.grow e hr hs i)
  slack w R hr := by
    obtain ⟨S,hs,hS⟩ := U.slack w R hr
    obtain ⟨T,ht,hT⟩ := V.slack w R hr
    refine ⟨max S T,hs.trans (le_max_left ..),?_⟩
    filter_upwards [hS,hT] with i hi hj
    intro p hp q h
    exact ⟨U.grow le_rfl hs (le_max_left ..) _ (hi p hp.1 q h),
      V.grow le_rfl ht (le_max_right ..) _ (hj p hp.2 q h)⟩

def Subset (U V : Region a E) :=
  ∀ (w : Witness a) (R : ℝ), 0 ≤ R → ∀ i, U.zone w R i ⊆ V.zone w R i

lemma Fits.mono (h : U.Fits w x) (e : U.Subset V) : V.Fits w x := by
  obtain ⟨R,hr,hR⟩ := h
  refine ⟨R,hr,?_⟩
  filter_upwards [hR] with i hi
  exact fun z hz => hi z (fun he => hz (e _ _ hr _ he))

lemma Fits.inter (h : U.Fits w x) (k : V.Fits w x) : (U.inter V).Fits w x := by
  obtain ⟨R,hr,hR⟩ := h
  obtain ⟨S,hs,hS⟩ := k
  refine ⟨max R S,hr.trans (le_max_left ..),?_⟩
  filter_upwards [hR,hS] with i hi hj
  intro p hp
  by_cases q : p ∈ U.zone w R i
  · exact hj p (fun he => hp ⟨U.grow le_rfl hr (le_max_left ..) _ q,
      V.grow le_rfl hs (le_max_right ..) _ he⟩)
  · exact hi p q

variable [NormedSpace ℝ E]

lemma Subset.le (h : U.Subset V) : U.mark ≤ V.mark := by
  intro g hg
  obtain ⟨w,x,k,u,rfl⟩ := out hg
  exact ⟨w,x,k,u.mono h,rfl⟩

lemma mark_inter (U V : Region a E) : (U.inter V).mark = U.mark ⊓ V.mark := by
  apply le_antisymm
  · exact le_inf (Subset.le (fun _ _ _ _ => Set.inter_subset_left))
      (Subset.le (fun _ _ _ _ => Set.inter_subset_right))
  · rintro g ⟨hu,hv⟩
    obtain ⟨w,x,k,u,rfl⟩ := out hu
    obtain ⟨v,h⟩ := (mem k).mp hv
    exact (mem k).mpr ⟨w.meet v,(u.relax (w.left v)).inter (h.relax (w.right v))⟩

lemma mark_union_le (U V : Region a E) : U.mark ⊔ V.mark ≤ (U.union V).mark :=
  sup_le (Subset.le (fun _ _ _ _ => Set.subset_union_left))
    (Subset.le (fun _ _ _ _ => Set.subset_union_right))

lemma mark_disjoint (h : ∀ (w : Witness a) R, 0 ≤ R → ∀ᶠ i in cofinite,
    Disjoint (U.zone w R i) (V.zone w R i)) : Disjoint U.mark V.mark := by
  rw [disjoint_iff,← mark_inter]
  apply le_bot_iff.mp
  intro g hg
  obtain ⟨w,x,hx,⟨R,hr,hR⟩,rfl⟩ := out hg
  rw [Subgroup.mem_bot]
  apply Subtype.ext
  change germ x = 1
  rw [← map_one (germ (I:=I) (G:=Equiv.Perm E)),germ_eq]
  filter_upwards [hR,h w R hr] with i hi hd
  apply Equiv.ext
  intro z
  exact hi z (fun he => disjoint_left.mp hd he.1 he.2)

end HaefligerThurston.ThinArray.Region
