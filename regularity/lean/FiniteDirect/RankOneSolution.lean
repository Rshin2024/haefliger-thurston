import FiniteDirect.Order
import FiniteDirect.RankOneConnector
import FiniteDirect.RankOneCover

/-!
# Reduction of the rank-one fundamental group to the two arrows

Each marked arrow can move to a unit or to the reference reflection.
At the latter, the two possible frame signs give the reference edge
and its reversal.
-/
noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteOrderTools.FiniteGerms.RankOne
open scoped Topology unitInterval

omit [FiniteDirect.Regularity] in
lemma joined_normal (M : G) : Joined M (normal (negative M)) := by
  let v : Label 1 := (0,M)
  exact (show Joined (reference (negative M)) v from ⟨joinLabel v⟩).symm.map continuous_snd

lemma unit_row (M : G) : row (unit 0,M) = frozen (0,M) 1 :=
  row_mark (frozen (0,M) 1)

variable (q : Arrow (Model 1))

lemma start_positive (hs : src q = 0) :
    label (row (q,1)) 0 = reference false := by
  rw [row_start]
  exact Prod.ext hs rfl

lemma end_negative (ht : tgt q = 0) (hd : (derivative q).val = -1) :
    label (row (q,1)) 1 = reference true := by
  rw [row_end]
  change (tgt q,derivative q * 1) = _
  rw [mul_one]
  exact Prod.ext ht (Units.ext hd)

lemma other_orientation (hi : inverse q = q)
    (hb : label (row (q,1)) 1 = reference true) :
    row (q,normal true) = rev (row (q,1)) := by
  let s : FramedString 1 1 := row (q,1)
  have e : mark (rev s) = (q,normal true) :=
    Prod.ext ((inverse_entry s.str 0 1).trans
      ((congrArg inverse (row_arrow (q,1))).trans hi)) (congrArg (fun v : Label 1 => v.2) hb)
  exact (congrArg row e.symm).trans (row_mark _)

lemma coherent (hs : src q = 0) (ht : tgt q = 0) (hi : inverse q = q)
    (hd : (derivative q).val = -1)
    (ha : ∀ a : Arrow (Model 1), Joined a (unit 0) ∨ Joined a q) :
    ∃ C : Connector hub, C.Coherent := by
  let s : FramedString 1 1 := row (q,1)
  have a := start_positive q hs
  have b := end_negative q ht hd
  let C := routes (crossing s a b)
  have e : C.Respects s := crosses s a b
  have both (i : Bool) : C.Respects (row (q,normal i)) := by
    cases i
    · exact e
    rw [other_orientation q hi b]
    exact Connector.reverse e
  refine ⟨C,fun u => ?_⟩
  rw [← row_mark u]
  let p := mark u
  rcases ha p.1 with h|h
  · apply Connector.move (h.prod (Joined.refl p.2))
    rw [unit_row]
    exact C.frozen_respects _
  exact Connector.move (h.prod (joined_normal p.2)) (both _)

theorem conclusion (hs : src q = 0) (ht : tgt q = 0) (hi : inverse q = q)
    (hd : (derivative q).val = -1)
    (ha : ∀ a : Arrow (Model 1), Joined a (unit 0) ∨ Joined a q)
    (x : Framed 1) : Subsingleton (π_ 1 (Framed 1) x) := by
  obtain ⟨C,hC⟩ := coherent q hs ht hi hd ha
  exact C.loops hC x

end FiniteOrderTools.FiniteGerms.RankOne
