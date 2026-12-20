import Disproof.GSpread
import Disproof.GMany
import Disproof.GWindow
import Family.GBase
import FiniteDirect.EvenHalving

/-!
# Independent cycles after freeing all spatial coordinates

The marked cube inherits the family by retraction. Each suspension uses
the lower homology bound on every internal rectangle in that coordinate.
-/
noncomputable section
namespace HTFamily.G
open FiniteOrderTools Strip
open FiniteTransport FiniteTransport.Box
open HTNegative.Reverse

private theorem many_cube (n : ℕ) [FiniteDirect.Regularity] (last : Box.Last n)
    (h : ManyCycles (transports n) 1) :
    ManyCycles (obj (unitRegion n)) (n+1) := by
  let l : Fin n → ℝ := fun _ => -1
  let u : Fin n → ℝ := fun _ => 1
  have hu : ∀ i, l i < u i := fun _ => neg_lt_self zero_lt_one
  have unmark (j : ℕ) (A : Finset (Fin n)) (hA : A.card + j = n) :
      ManyCycles (obj (walls l u A)) (j+1) := by
    induction j generalizing A with
    | zero =>
      have e : A = Finset.univ := Finset.eq_univ_of_card A (by simpa using hA)
      subst A
      let win := wallWindow l u hu
      exact h.retract win.back win.out (fun _ t => expanded_inward win t)
    | succ j ih =>
      have c : A.card < (Finset.univ : Finset (Fin n)).card := by
        rw [Finset.card_univ, Fintype.card_fin]
        omega
      obtain ⟨r, _, hr⟩ := Finset.exists_mem_notMem_of_card_lt_card c
      let D : Slab n := ⟨l, u, hu, r, A, hr⟩
      have count : (insert D.r D.walls).card + j = n := by
        rw [Finset.card_insert_of_notMem D.free]
        change A.card + 1 + j = n
        omega
      have lower : D.BothEnds (j+1) := by
        intro a b hab
        rw [D.closed, Nat.add_comm j 1]
        exact walls_fill last Box.free j _ count _ _ (D.updated_lt a b hab)
      change ManyCycles (obj (walls D.l D.u D.walls)) _
      rw [← D.same]
      apply spread D (D.lt D.r) lower
      rw [D.closed]
      simpa using ih _ count
  have empty : walls l u ∅ = unitRegion n := by
    refine region_eq rfl ?_
    ext x
    simp [walls, unitRegion]
  rw [← empty]
  exact unmark n ∅ (by simp)

theorem many_free (d : ℕ) [NeZero d] (h : ManyCycles (joint d) 1) :
    ManyCycles (@FiniteTransport.Box.obj (reg d) (2*d) (unitRegion (2*d))) (2*d+1) := by
  let _ := reg d
  exact many_cube (2*d) (Box.last (2*d) (HTFamily.G.first d)) h

end HTFamily.G
