import FiniteSlotBands

/-!
# Finite-exception cycles are homologous to sums of gapped chains

The stronger formula applies to an arbitrary input chain, with gaps
chosen outside any additional compact set specified in advance.
-/

noncomputable section
namespace HaefligerThurston.FiniteSlot.System
open Placement.Linear (Model)
open Placement.Linear.Model Refinement Set Filter Trees
open FreeAbelianGroup

variable {M : Model} {A : Action M} {E J W I : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Finite I] [Finite W] {n m k : ℕ} {K : Set E}
  {D : System A E J} {H : J → AddSubgroup (FreeAbelianGroup W)}
  {U : Rooms I E} {z : Col W (slots E M)}

theorem reduction [NeZero m] (h : D.Allows U.total) (hz : z ∈ (D.full H U.total).fit (n+1))
    (hc : IsCompact K) (e : K ⊆ U.total) (c : n+1 < m) :
    ∃ (L : Set E) (T : Nest U L), K ⊆ L ∧ IsCompact L ∧
      ∀ᶠ k : ℕ in atTop,
        (Trees.hom A (T.selectors m) k).comp z ∈ (D.full H U.total).fit (n+2) ∧
        (∀ i : Fin m, (Trees.part A (T.selectors m) i k).comp z ∈
          (D.atGap H (T.center i).total).fit (n+1)) ∧
        (slots E M).d.comp ((Trees.hom A (T.selectors m) k).comp z) +
          (Trees.hom A (T.selectors m) k).comp ((slots E M).d.comp z) =
          z - ∑ i : Fin m, (Trees.part A (T.selectors m) i k).comp z := by
  have hp := ((D.mem H).mp hz).1
  obtain ⟨F,hF,hv⟩ := finite_columns (M:=slots E M) (z:=z)
    (fun w => ((mark U.total).product D.tail.compact).ker_block (hp w))
  obtain ⟨B,hB,eB,hb⟩ := supported_pairs D.tail.compact hF U.total
  obtain ⟨T⟩ := Nest.exists_nest (hc.union hB) (union_subset e eB)
  refine ⟨_,T,subset_union_left,hc.union hB,?_⟩
  filter_upwards [fragment_span A (T.selectors m) (T.good m)
    (show n+1 < Fintype.card (Fin m) by simpa using c) hF] with k hk
  have r := bands T h hk (hc.union hB) hz hv
    (fun w => supported_larger _ subset_union_right (hb _ (hv w) (hp w)))
  exact ⟨r.1,r.2,hom_identity T hk hv⟩

theorem reduce_cycle [NeZero m] (h : D.Allows U.total)
    (hz : z ∈ (D.full H U.total).C.cycles (n+1)) (c : n+1 < m) :
    ∃ (L : Set E) (T : Nest U L) (v : Col W (slots E M)) (y : Fin m → Col W (slots E M)),
      v ∈ (D.full H U.total).fit (n+2) ∧
      (∀ i : Fin m, y i ∈ (D.atGap H (T.center i).total).fit (n+1)) ∧
      (slots E M).d.comp v = z - ∑ i, y i := by
  obtain ⟨L,T,_,_,g⟩ := reduction h hz.1 isCompact_empty (empty_subset _) c
  obtain ⟨k,hv,he,r⟩ := g.exists
  rw [show (slots E M).d.comp z = 0 from hz.2,AddMonoidHom.comp_zero,add_zero] at r
  exact ⟨L,T,_,_,hv,he,r⟩

end HaefligerThurston.FiniteSlot.System
