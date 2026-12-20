import Disproof.GWindow
import FiniteDirect.BoxCycle

/-!
# Reverse the two spatial cuts on the square

The degree-one transport input supplies the lower range on every internal
rectangle. Each use of the reverse step marks one coordinate of the square.
-/
noncomputable section
namespace HTNegative.Reverse
open FiniteOrderTools Strip
open FiniteTransport FiniteTransport.Box

variable [FiniteDirect.Regularity]

theorem by_reverse_step
    (step : ∀ {m : ℕ} (D : Slab 2) {l u : ℝ}, l < u → D.BothEnds m →
      Acyclic (obj (D.plain l u)) (m+2) →
      Acyclic (obj (D.region l u True True ∅)) (m+1))
    (h1 : CategoryTheory.Limits.IsZero
      ((FiniteTransport.simplicial 2).homology (ModuleCat.of ℤ ℤ) 1))
    (h : Acyclic (obj (unitRegion 2)) 4) :
    CategoryTheory.Limits.IsZero
      ((FiniteTransport.simplicial 2).homology (ModuleCat.of ℤ ℤ) 2) := by
  have mark (D : Slab 2) (j : ℕ) (hc : (insert D.r D.walls).card + j = 2)
      (hf : Acyclic (obj (walls D.l D.u D.walls)) (1+j+2)) :
      Acyclic (obj (walls D.l D.u (insert D.r D.walls))) (1+j+1) := by
    have lower : D.BothEnds (1+j) := by
      intro a b hab
      rw [D.closed]
      exact walls_fill (Box.last 2 h1) Box.free j _ hc _ _ (D.updated_lt a b hab)
    rw [← D.same] at hf
    have hm := step D (D.lt D.r) lower hf
    rw [D.closed] at hm
    simpa using hm
  let l : Fin 2 → ℝ := fun _ => -1
  let u : Fin 2 → ℝ := fun _ => 1
  have hu : ∀ i, l i < u i := fun _ => neg_lt_self zero_lt_one
  have empty : walls l u ∅ = unitRegion 2 := by
    refine region_eq rfl ?_
    ext x
    simp [walls, unitRegion]
  rw [← empty] at h
  let D : Slab 2 := ⟨l, u, hu, 0, ∅, by decide⟩
  have first : Acyclic (obj (walls l u {0})) 3 := by
    simpa [D] using mark D 1 (by simp [D]) h
  let E : Slab 2 := ⟨l, u, hu, 1, {0}, by decide⟩
  have both : insert (1 : Fin 2) ({0} : Finset (Fin 2)) = Finset.univ := by decide
  apply transport_exact l u hu
  simpa [E, both] using mark E 0 (by simp [E]) first

end HTNegative.Reverse
