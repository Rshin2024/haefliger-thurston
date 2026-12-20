import FiniteSlotControl

/-!
# Compact plot homology of an open convex region

Injectivity uses a compression fixing the support of the given cycle
pointwise. Surjectivity uses the ordinary prism of the compression.
-/

noncomputable section
namespace HaefligerThurston.FiniteSlot.Interior
open Rapid Set Metric
open Placement.Linear (Model ordinary conjugate ordinaryTrack)
open Placement.Linear.Model Refinement Assembly

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {n p : ℕ} {U V : Set E}

lemma read_injective (hu : IsOpen U) (cu : Convex ℝ U) (nu : U.Nonempty) (n : ℕ) :
    Function.Injective ((read U).chain.map n) := by
  apply ((read U).chain.map_injective_iff n).mpr
  rintro z hz ⟨v,hv,he⟩
  have h : z ∈ (space U).grade n := hz.1
  have k : v ∈ (ordinary E).grade (n+1) := hv
  change (ordinary E).d v = (read U).linear z at he
  obtain ⟨K,hK,eK,hz⟩ := common_read ((space U).grade_le _ h)
  obtain ⟨B,hB,hv⟩ := common_all ((ordinary E).grade_le _ k)
  obtain ⟨g,_,fix,into⟩ := Local.squeeze isOpen_univ (convex_univ : Convex ℝ (univ : Set E))
    hu cu (subset_univ _) nu hK eK hB (subset_univ _)
  obtain ⟨w,hw,ew⟩ := lift_conjugate k hv hB into
  refine ⟨_,hw,read_inj _ ?_⟩
  change (read U).linear ((space U).d w) = _
  rw [← Map.commute,ew,Map.commute,he,fixed_chain hz fix]

lemma read_surjective (hu : IsOpen U) (cu : Convex ℝ U) (nu : U.Nonempty) (n : ℕ) :
    Function.Surjective ((read U).chain.map (n+1)) := by
  apply ((read U).chain.map_surjective_iff _).mpr
  intro z hz
  have h : z ∈ (ordinary E).grade (n+1) := hz.1
  have hd : (ordinary E).d z = 0 := hz.2
  obtain ⟨B,hB,hz⟩ := common_all ((ordinary E).grade_le _ h)
  obtain ⟨g,⟨p,r,hi,_⟩,_,into⟩ := Local.squeeze isOpen_univ (convex_univ : Convex ℝ (univ : Set E))
    hu cu (subset_univ _) nu isCompact_empty (empty_subset _) hB (subset_univ _)
  obtain ⟨v,hv,ev⟩ := lift_conjugate h hz hB into
  let T := ordinaryTrack hi
  refine ⟨v,⟨hv,?_⟩,_,T.prism_grade ((ordinary E).grade_le _ h),?_⟩
  · change (space U).d v = 0
    apply read_inj U
    rw [← Map.commute,ev,Map.commute,hd,map_zero,map_zero]
  have e := T.prism_boundary h
  rw [hd,map_zero,add_zero] at e
  change (ordinary E).d (T.prism z) = (read U).linear v - z
  rw [ev]
  exact e.symm

theorem low (hu : IsOpen U) (cu : Convex ℝ U) (nu : U.Nonempty)
    (h : Basis.AcyclicBelow (ordinary E).complex p) :
    Basis.AcyclicBelow (space U).complex p := by
  intro i hi hp
  have : Subsingleton ((ordinary E).complex.H i) := h _ hi hp
  exact Function.Injective.subsingleton (read_injective hu cu nu i)

lemma read_natural (e : U ⊆ V) (n : ℕ) (x : (space U).complex.H n) :
    (read V).chain.map n ((incl e).chain.map n x) = (read U).chain.map n x := by
  obtain ⟨v,rfl⟩ := (space U).complex.cls_surj n x
  rw [ChainMap.map_cls,ChainMap.map_cls,ChainMap.map_cls]
  exact congrArg _ (Subtype.ext (read_incl e v.val))

theorem inclusion (hu : IsOpen U) (cu : Convex ℝ U) (nu : U.Nonempty)
    (hv : IsOpen V) (cv : Convex ℝ V) (e : U ⊆ V) (n : ℕ) :
    Function.Bijective ((incl e).chain.map (n+1)) := by
  constructor
  · intro x y h
    apply read_injective hu cu nu (n+1)
    rw [← read_natural e,← read_natural e (n+1) y,h]
  intro z
  obtain ⟨x,hx⟩ := read_surjective hu cu nu n ((read V).chain.map _ z)
  exact ⟨x,read_injective hv cv (nu.mono e) _ ((read_natural e _ _).trans hx)⟩

end HaefligerThurston.FiniteSlot.Interior
