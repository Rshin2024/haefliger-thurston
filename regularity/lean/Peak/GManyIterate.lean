import Peak.GBase
import Disproof.GSpread
import Disproof.GWindow
import Range.Theorem

/-!
# Independent cycles at the first degree beyond the strict range

The marked cube inherits the transport classes by retraction. At each
suspension the lower range on every internal slab follows from the same
transport bound, with one extra degree for each already free coordinate.
-/
noncomputable section
namespace Peak.G
open FiniteOrderTools Strip
open FiniteTransport FiniteTransport.Box
open HTNegative.Reverse

private theorem many_cube {n k : ℕ} [FiniteDirect.Regularity]
    (low : Acyclic (transports n) k) (h : ManyCycles (transports n) k) :
    ManyCycles (obj (unitRegion n)) (k+n) := by
  let l : Fin n → ℝ := fun _ => -1
  let u : Fin n → ℝ := fun _ => 1
  have hu : ∀ i, l i < u i := fun _ => neg_lt_self zero_lt_one
  have unmark (j : ℕ) (A : Finset (Fin n)) (hA : A.card + j = n) :
      ManyCycles (obj (walls l u A)) (k+j) := by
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
      have lower : D.BothEnds (k+j) := by
        intro a b hab
        rw [D.closed]
        exact HTRange.CGeom.walls low j _ count _ _ (D.updated_lt a b hab)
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

theorem many_free {d : Shape} (low : (d.p-1)*d.d < d.n)
    (h : ManyCycles (joint d) (d.p-1)) :
    ManyCycles (@FiniteTransport.Box.obj (reg d) d.n (unitRegion d.n)) (d.n+d.p-1) := by
  let _ := reg d
  have lower : Acyclic (transports d.n) (d.p-1) := by
    apply ((transports d.n).acyclic_iff (d.p-1)).mpr
    intro i hi he
    exact HTRange.joint_homology d.n (d.d+1) i (Nat.succ_le_succ d.hd) hi
      ((Nat.mul_le_mul_right d.d he).trans_lt low)
  have hp := d.hp
  rw [show d.n+d.p-1 = d.p-1+d.n by omega]
  exact many_cube lower h

end Peak.G
