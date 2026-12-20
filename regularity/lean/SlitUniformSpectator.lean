import SlitSpectator

/-!
# Spectator fillings with a common finite list of directions

A finite family of input columns is interpreted at one common stage.
The output uses the same stage and introduces no extra columns.
-/

noncomputable section
namespace HaefligerThurston.ThinArray.Slit.Uniform
open Rapid Set Real AffinePlot Placement.Linear Tail

variable {I E P H K J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {a : Weight I} {n p : ℕ}
  (B : H → Coordinates I E (ℝ × P)) (U : Shape I E) (j : H) (X : Medium a E)

omit [FiniteDimensional ℝ P] in
lemma stage_inside (a : Weight I) (s : Finset H) :
    (((list B U j).stage s).solid a).Subset (U.solid a) := by
  intro w R hr i z hz
  refine ⟨hz.1,?_⟩
  have h := hz.2
  rw [ListOfShapes.covers] at h
  rcases h with h|⟨_,_,h⟩ <;> exact h.2

omit [FiniteDimensional ℝ P] in
lemma common_stage (z : J →₀ X.model.A)
    (hz : ∀ k, z k ∈ (relative B U j X).union.C.cycles n) :
    ∃ s : Finset H, ∀ k, z k ∈ ((relative B U j X).stage s).C.cycles n := by
  classical
  let F := relative B U j X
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

theorem spectator (e : U.mark a ≤ X.val) {S : K → I → Set E}
    (hs : Selected (U.solid a) S) (hp : 0 < p) (h : Family.Low I P p) (hn : n < p)
    (z : J →₀ X.model.A) (hz : ∀ k, z k ∈ (relative B U j X).union.C.cycles n) :
    ∃ w : J →₀ X.model.A,
      (∀ k, w k ∈ (relative B U j X).union.fit (n+1) ∧ X.model.d (w k) = z k) ∧
      (∀ k, z k = 0 → w k = 0) ∧
      ∀ k c l, (sheetMap X (S k)).linear (Discrete.row c z l) = 0 →
        (sheetMap X (S k)).linear (Discrete.row c w l) = 0 := by
  obtain ⟨s,hz'⟩ := common_stage B U j X z hz
  let V := (list B U j).stage s
  have h₀ := (stage_resolved B U j a hp h s).self.lower
  obtain ⟨T,hT⟩ := solves V X ((stage_le B U j a s).trans e)
    (hs.mono (stage_inside B U j a s)) hp h₀ hn
  obtain ⟨h₁,h₂,h₃⟩ := hT.spectator z hz'
  refine ⟨z.mapRange T (map_zero _),?_,h₂,h₃⟩
  exact fun k => ⟨⟨s,(h₁ k).1⟩,(h₁ k).2⟩

end HaefligerThurston.ThinArray.Slit.Uniform
