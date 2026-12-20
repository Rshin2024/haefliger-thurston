import FirstOrder.Base
import FiniteDirect.BoxCycle

/-!
# Spatial fillings in every degree at order one

The window maps retract compactly supported transports onto a fully
marked rectangle. Freeing a coordinate needs fillings one degree lower
on all internal rectangles, with the two new sides marked.
-/
noncomputable section
namespace HTFirst.Geometry
open FiniteOrderTools FiniteTransport

theorem walls_fill {n : ℕ} (joint : ∀ N, Strip.Acyclic (Box.transports n) N)
    (j : ℕ) (A : Finset (Fin n)) (hA : A.card + j = n)
    (l u : Fin n → ℝ) (hu : ∀ i, l i < u i) (N : ℕ) :
    Strip.Acyclic (Box.obj (Box.walls l u A)) N := by
  induction j generalizing A l u N with
  | zero =>
    have e : A = Finset.univ := Finset.eq_univ_of_card A (by simpa using hA)
    subst A
    let win := Box.wallWindow l u hu
    exact (joint N).retract win.out win.back (fun _ t => win.retract t)
  | succ j ih =>
    have c : A.card < (Finset.univ : Finset (Fin n)).card := by
      rw [Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨r, _, hr⟩ := Finset.exists_mem_notMem_of_card_lt_card c
    let D : Box.Slab n := ⟨l, u, hu, r, A, hr⟩
    have count : (insert D.r D.walls).card + j = n := by
      rw [Finset.card_insert_of_notMem D.free]
      change A.card + 1 + j = n
      omega
    change Strip.Acyclic (Box.obj (Box.walls D.l D.u D.walls)) N
    rw [← D.same]
    apply D.step (Box.free D) _ (D.lt D.r)
    intro a b hab
    rw [D.closed]
    exact ih _ count _ _ (D.updated_lt a b hab) (N-1)

theorem cube {n : ℕ} (joint : ∀ N, Strip.Acyclic (Box.transports n) N) (N : ℕ) :
    Strip.Acyclic (Box.obj (Box.unitRegion n)) N := by
  have empty : Box.walls (fun _ : Fin n => -1) (fun _ => 1) ∅ = Box.unitRegion n := by
    refine Box.region_eq rfl ?_
    ext x
    simp [Box.walls, Box.unitRegion]
  rw [← empty]
  exact walls_fill joint n ∅ (by simp) _ _ (fun _ => neg_lt_self zero_lt_one) N

end HTFirst.Geometry
