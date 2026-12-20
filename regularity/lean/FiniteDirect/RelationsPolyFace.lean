import FiniteDirect.RelationsPolynomial

/-! Minimal faces and smooth polynomial records for finite families of singular simplices. -/
noncomputable section
namespace FiniteDirect.Recovery.Relations.Poly

open FiniteOrderTools Hur FiniteTransport
open scoped ContDiff

variable {A Y : Type} [TopologicalSpace Y] {p q j : ℕ}

/-- Successively omit a zero barycentric coordinate. The procedure stops on
a face where every coordinate is positive, even for a vertex of the simplex. -/
theorem interior_face (x : Δ q) :
    ∃ p, ∃ v : Inc p q, ∃ u : Δ p, (∀ i, 0 < u.val i) ∧ stdSimplex.map v u = x := by
  induction q with
  | zero =>
    refine ⟨0, OrderEmbedding.ofStrictMono id strictMono_id, x, ?_, stdSimplex.map_id_apply x⟩
    intro i
    exact lt_of_le_of_ne (x.property.1 i) (fun h => rim_empty x ⟨i,h.symm⟩)
  | succ q ih =>
    by_cases h : Rim x
    · obtain ⟨i,y,hy⟩ := Hur.rim_insert h
      obtain ⟨p,v,u,hu,he⟩ := ih y
      refine ⟨p, v.trans i.succAboveOrderEmb, u, hu, ?_⟩
      change stdSimplex.map (i.succAbove ∘ v) u = x
      rw [← stdSimplex.map_comp_apply, he]
      exact hy
    · refine ⟨q+1, OrderEmbedding.ofStrictMono id strictMono_id, x, ?_, stdSimplex.map_id_apply x⟩
      intro i
      exact lt_of_le_of_ne (x.property.1 i) (fun he => h ⟨i,he.symm⟩)

