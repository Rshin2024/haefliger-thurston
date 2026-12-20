import SlitLayerComparison

/-!
# Simultaneous spectator equations in the presence of several components
-/

noncomputable section
namespace HaefligerThurston.ThinArray.Slit.Layers
open Rapid Set Filter Real AffinePlot Placement.Linear Tail

variable {I E H K J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {a : Weight I} {n p : ℕ} (D : Layers a E H) (X : Medium a E)

lemma common_stage (z : J →₀ X.model.A)
    (hz : ∀ k, z k ∈ (D.relative X).union.C.cycles n) :
    ∃ s : Finset H, ∀ k, z k ∈ ((D.relative X).stage s).C.cycles n := by
  classical
  let F := D.relative X
  choose f hf using fun k => (F.union_mem).mp (hz k).1
  let s := z.support.biUnion f
  refine ⟨s,?_⟩
  intro k
  by_cases he : z k = 0
  · rw [he]
    exact AddSubgroup.zero_mem _
  have h : f k ⊆ s := fun l hl => Finset.mem_biUnion.mpr
    ⟨k,Finsupp.mem_support_iff.mpr he,hl⟩
  exact ⟨F.mono h n (hf k),(hz k).2⟩

theorem spectator (e : D.Within X) {S : K → I → Set E} (hs : D.Inside S)
    (hp : 0 < p) (h : D.Resolves p) (hn : n < p)
    (z : J →₀ X.model.A) (hz : ∀ k, z k ∈ (D.relative X).union.C.cycles n) :
    ∃ w : J →₀ X.model.A,
      (∀ k, w k ∈ (D.relative X).union.fit (n+1) ∧ X.model.d (w k) = z k) ∧
      (∀ k, z k = 0 → w k = 0) ∧
      ∀ k c l, (sheetMap X (S k)).linear (Discrete.row c z l) = 0 →
        (sheetMap X (S k)).linear (Discrete.row c w l) = 0 := by
  obtain ⟨s,hz'⟩ := D.common_stage X z hz
  obtain ⟨T,hT⟩ := (D.patch s).solves X (e s) (hs s) hp (h s).lower hn
  obtain ⟨h₁,h₂,h₃⟩ := hT.spectator z hz'
  exact ⟨z.mapRange T (map_zero _),fun k => ⟨⟨s,(h₁ k).1⟩,(h₁ k).2⟩,h₂,h₃⟩

end HaefligerThurston.ThinArray.Slit.Layers
