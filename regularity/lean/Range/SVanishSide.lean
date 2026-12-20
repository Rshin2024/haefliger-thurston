import Range.SVanish
import Range.SPoint
import Range.SMask

/-! The side test can be used directly on any further clopen refinement. -/
noncomputable section
namespace HTRange.S
open FiniteTransport

variable {n r p k B : ℕ} {M : Marks} {g : Grid p n (r-1) B} {z : Seeds n r p M}

theorem Bundle.label_vanish_sideSet (b : Bundle g z) (hg : g.Good) (hB : 2 ≤ B)
    (hz : Moore (Y n r M Set.univ) z) (s : Cell p B k)
    {A : Set (E n)} (hA : Split (g.K s.val.slots) A)
    (i : Fin p) (e : ℕ) (he : e ≤ 1)
    (h : A ⊆ g.K (s.val.slots ∩ sideSet s.val i e)) :
    (zKeep n r M hA).linear (b.label s) = 0 := by
  obtain ⟨c,hc⟩ := point_side hB i e he
  refine b.label_vanish (Nat.zero_lt_of_lt i.isLt) hz s hA c ?_
  intro a ha had v
  obtain ⟨x,hx,hA'⟩ := Set.not_disjoint_iff.mp had
  have hm : a ∈ sideSet s.val i e :=
    (slot_mem_mask hg (s := s.val) (sideSet_admissible (by omega) s.val i e he) ha hx).mp
      (h hA')
  exact hc _ (ha.2 (Fin.cast (congrArg Nat.succ s.property.symm) v))
    (hm (Fin.cast (congrArg Nat.succ s.property.symm) v))

/-- At depth zero, the non-staircase case of the incidence test supplies
    the missing vertex directly on the normalized shape. -/
theorem Bundle.label_vanish_zeroSlot (b : Bundle g z) (hg : g.Good) (hp : 0 < p)
    (hz : Moore (Y n r M Set.univ) z) (s : Cell p B k)
    {A : Set (E n)} (hA : Split (g.K s.val.slots) A) (h : A ⊆ g.slot 0)
    (c : Fin (p+1)) (miss : ∀ i, (point B (s.V i)).val c = 0) :
    (zKeep n r M hA).linear (b.label s) = 0 := by
  refine b.label_vanish hp hz s hA c ?_
  intro a ha had i
  have h0 : a = 0 := by
    by_contra hn
    exact had ((hg.sep ha.1 (fun _ => Nat.zero_le _) hn).mono_right h)
  rw [h0, zero_join]
  exact miss i

end HTRange.S
