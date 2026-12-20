import FiniteDirect.RelationsSphere

/-! A common finite list of top simplices, including a coface for every
prescribed facet. Repeating the first vertex also works in degree zero. -/
noncomputable section
namespace FiniteDirect.Recovery.Relations

open FiniteOrderTools Hur Hur.SphereGlue FiniteGerms FiniteTransport

private def repeatFirst {Y : Type} [TopologicalSpace Y] {k : ℕ}
    (a : C(Δ k,Y)) : C(Δ (k+1),Y) :=
  a.comp (Above.indexMap (0 : Fin (k+1)).predAbove)

private theorem face_repeatFirst {Y : Type} [TopologicalSpace Y] {k : ℕ}
    (a : C(Δ k,Y)) : (Above.sing Y).face 0 (repeatFirst a) = a := by
  have he : (0 : Fin (k+1)).predAbove ∘ (0 : Fin (k+2)).succAbove = id := by
    funext i
    exact Fin.predAbove_succAbove (0 : Fin (k+1)) i
  apply ContinuousMap.ext
  intro x
  change a (stdSimplex.map (0 : Fin (k+1)).predAbove
    (stdSimplex.map (0 : Fin (k+2)).succAbove x)) = a x
  rw [stdSimplex.map_comp_apply, he, stdSimplex.map_id_apply]

theorem finite_carrier {ι Y : Type} [Fintype ι] [TopologicalSpace Y] {k : ℕ}
    (f : ι → C(Edge k,Y)) (w : (Above.sing Y).Ch (k+1)) :
    ∃ g : Finset C(Δ (k+1),Y), (∀ a ∈ w.support, a ∈ g) ∧
      ∀ c i, ∃ a ∈ g, (Above.sing Y).face 0 a = facet (f c) i := by
  classical
  let pad (p : ι × Fin (k+2)) := repeatFirst (facet (f p.1) p.2)
  refine ⟨w.support ∪ Finset.univ.image pad, fun _ ha => Finset.mem_union_left _ ha, ?_⟩
  intro c i
  exact ⟨pad (c,i), Finset.mem_union_right _ (Finset.mem_image.mpr
    ⟨(c,i), Finset.mem_univ _, rfl⟩), face_repeatFirst _⟩

end FiniteDirect.Recovery.Relations

