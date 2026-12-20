import Range.GBase
import Range.BSplit
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.MetricSpace.Thickening

/-! # Restricting the round cover to a clopen part of a compact arrangement -/
noncomputable section
namespace HTRange
open FiniteTransport Metric

variable {n : ℕ} {K W : Set (E n)}

private lemma whole_segment (hw : Split K W) {a b : E n}
    (hs : segment ℝ a b ⊆ K) (h : (segment ℝ a b ∩ W).Nonempty) :
    segment ℝ a b ⊆ W := by
  let f : ↥(segment ℝ a b) → ↥K := fun x => ⟨x.val, hs x.property⟩
  have hf : Continuous f := continuous_subtype_val.subtype_mk _
  let _ : PreconnectedSpace ↥(segment ℝ a b) :=
    isPreconnected_iff_preconnectedSpace.mp (convex_segment a b).isPreconnected
  obtain ⟨x,hx,hxW⟩ := h
  have e := (hw.clopen.preimage hf).eq_univ ⟨⟨x,hx⟩,hxW⟩
  intro y hy
  change (⟨y,hy⟩ : ↥(segment ℝ a b)) ∈ f ⁻¹' (Subtype.val ⁻¹' W)
  rw [e]
  exact Set.mem_univ _

/-- Retain exactly the balls whose common segment anchor lies in the piece.
A small enough approximation radius forces every ball meeting the piece to
have its anchor there, even when an isolated slot needs a large ball. -/
theorem Cover.restrict (cov : Cover K) (hK : IsCompact K) (hw : Split K W) :
    Cover W := by
  classical
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨δ,hδ,sep⟩ := hw.clopen.isClosed.isCompact.exists_thickening_subset_open
    hw.clopen.isOpen (Set.Subset.refl _)
  intro ε hε
  obtain ⟨m,c,R,hR,disj,cover,star⟩ := cov (min δ ε) (lt_min hδ hε)
  choose a ha hit using star
  let J := {i : Fin m // a i ∈ W}
  let e : Fin (Fintype.card J) ≃ J := (Fintype.equivFin J).symm
  let j : Fin (Fintype.card J) → Fin m := fun i => (e i).val
  refine ⟨Fintype.card J, c ∘ j, R ∘ j, fun i => hR (j i), ?_, ?_, ?_⟩
  · intro i k hne
    exact disj (fun h => hne (e.injective (Subtype.ext h)))
  · intro x hx
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (cover (hw.sub hx))
    obtain ⟨b,hb,hd,hs⟩ := hit i x (ball_subset_closedBall hi)
    have hm : (⟨b,hb⟩ : K) ∈ thickening δ (Subtype.val ⁻¹' W : Set K) := by
      refine mem_thickening_iff.mpr ⟨⟨x,hw.sub hx⟩,hx,?_⟩
      change dist b x < δ
      rw [dist_comm]
      exact lt_of_lt_of_le hd (min_le_left _ _)
    have hai : a i ∈ W := whole_segment hw hs ⟨b,right_mem_segment ℝ _ _,sep hm⟩
      (left_mem_segment ℝ _ _)
    let v : J := ⟨i,hai⟩
    refine Set.mem_iUnion.mpr ⟨e.symm v,?_⟩
    simpa only [Function.comp_apply,j,e.apply_symm_apply] using hi
  · intro i
    have hanchor : a (j i) ∈ W := (e i).property
    refine ⟨a (j i),hanchor,?_⟩
    intro x hx
    obtain ⟨b,_,hd,hs⟩ := hit (j i) x hx
    have hsub := whole_segment hw hs ⟨_,left_mem_segment ℝ _ _,hanchor⟩
    exact ⟨b,hsub (right_mem_segment ℝ _ _),lt_of_lt_of_le hd (min_le_right _ _),hsub⟩

end HTRange
