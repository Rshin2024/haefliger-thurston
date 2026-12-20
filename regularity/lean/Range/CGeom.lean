import FiniteDirect.DirectAnswer
import FiniteDirect.RecoveryExtractNull

/-!
# From a bounded range of transport fillings to the framed germ fibre

Starting at degree p on a fully marked rectangle, each freed coordinate
raises the filling range by one. The resulting sphere test applies in
each degree through n + p. The transport input is vacuous at p = 0.
-/

noncomputable section
namespace HTRange
open FiniteOrderTools FiniteGerms
open scoped Topology

variable [FiniteDirect.Regularity]

namespace CGeom
open FiniteTransport

theorem walls {n p : ℕ} (joint : Strip.Acyclic (Box.transports n) p)
    (j : ℕ) (A : Finset (Fin n)) (hA : A.card + j = n)
    (l u : Fin n → ℝ) (hu : ∀ i, l i < u i) :
    Strip.Acyclic (Box.obj (Box.walls l u A)) (p + j) := by
  induction j generalizing A l u with
  | zero =>
    have e : A = Finset.univ := Finset.eq_univ_of_card A (by simpa using hA)
    subst A
    let win := Box.wallWindow l u hu
    exact joint.retract win.out win.back (fun _ t => win.retract t)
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
    change Strip.Acyclic (Box.obj (Box.walls D.l D.u D.walls)) _
    rw [← D.same]
    apply D.step (Box.free D) _ (D.lt D.r)
    intro a b hab
    rw [D.closed, show p + j.succ - 1 = p + j by omega]
    exact ih _ count _ _ (D.updated_lt a b hab)

theorem cube {n p : ℕ} (joint : Strip.Acyclic (Box.transports n) p) :
    Strip.Acyclic (Box.obj (Box.unitRegion n)) (n + p) := by
  have empty : Box.walls (fun _ : Fin n => -1) (fun _ => 1) ∅ = Box.unitRegion n := by
    refine Box.region_eq rfl ?_
    ext x
    simp [Box.walls, Box.unitRegion]
  rw [← empty, Nat.add_comm n p]
  exact walls joint n ∅ (by simp) _ _ (fun _ => neg_lt_self zero_lt_one)

open Above Hur.SphereGlue

theorem invisible {n m k N : ℕ} {d : FramedCover n m (Edge (k+1))} {h : Thick d}
    (t : Transport h) (hc : Strip.Acyclic (Box.obj (Box.unitRegion n)) N)
    (hk : k+1 ≤ N) : Invisible d.realize :=
  invisible_transfer (X := Box.obj (Box.unitRegion n)) (Y := Framed n) (k := k)
    t.label (hc k hk _ t.label_cycle) d.realize (boxReader h.base)
    (reader_good h.base) t.pathReader t.path_good t.first_match t.last_match

theorem atOrigin {n N : ℕ} (hn : 0 < n)
    (hc : Strip.Acyclic (Box.obj (Box.unitRegion n)) N)
    (k : ℕ) (hk : k ≤ N) : Subsingleton (π_ k (Framed n) (basepoint n)) := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    rcases k with _ | (_ | j)
    · exact Front.through_lower 0 n hn
    · rcases Nat.eq_or_lt_of_le hn with e | h
      · subst n
        exact rank_one_loop
      · exact Front.through_lower 1 n h
    · apply detect (by omega) (fun i hi => ih i hi (by omega))
      intro f
      obtain ⟨_, _, ⟨t⟩, e⟩ := Front.thick_family f
      obtain ⟨p⟩ := t.transport
      exact invisible_homotopic e (invisible p hc hk)

end CGeom

/-- Positive transport homology vanishing through p gives framed connectivity
through n + p at every basepoint of the derivative homotopy fibre. -/
theorem framed_of_joint (n p : ℕ) (hn : 0 < n)
    (joint : Strip.Acyclic (FiniteTransport.Box.transports n) p)
    (x : PlainFiniteHaefliger.Framed n) (k : ℕ) (hk : k ≤ n + p) :
    Subsingleton (π_ k (PlainFiniteHaefliger.Framed n) x) := by
  have rim : Direct.UpTo (Framed n) (n + p) := fun j hj =>
    FiniteDirect.Recovery.null_of_pi hn (basepoint n)
      (CGeom.atOrigin hn (CGeom.cube joint) j hj)
  exact (PlainFiniteHaefliger.homotopyEquivAt n x k).subsingleton_congr.mpr
    (rim.all_points (PlainFiniteHaefliger.fiberHomeo n x) k hk)

/-- No transport assumption is needed through the codimension. -/
theorem framed_zero (n : ℕ) (hn : 0 < n)
    (x : PlainFiniteHaefliger.Framed n) (k : ℕ) (hk : k ≤ n) :
    Subsingleton (π_ k (PlainFiniteHaefliger.Framed n) x) :=
  framed_of_joint n 0 hn (fun _ h => by omega) x k hk

end HTRange
