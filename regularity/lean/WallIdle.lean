import WallStageAdvance
import WallBlockFull

/-! The balanced resolution can be chosen so that every index occurs
when the vertex and symmetry tests are unrestricted. -/
noncomputable section
namespace HaefligerThurston.Fourier.Center
open Smooth Prefix Prefix.Graded Prefix.Torus Wall Wall.Tuples
open HaefligerThurston.Refinement.Tuples
variable {ι : Type} [Fintype ι] [DecidableEq ι] {H : Radius} {n m N p r k M : ℕ}


theorem chosen (ι : Type) [Fintype ι] [DecidableEq ι] (H : Radius) (m : ℕ) :
    ∃ b : Layer ι H m, b.Valid (stages ι H m) ∧ b.Complete := by
  have := nonempty ι H m
  exact Block.full_balanced _

lemma idle_layer (s : Schedule ι H N) (p : ℕ) (e : m ≤ N)
    (b : Layer ι H m) (hb : b.Valid (stages ι H m)) (f : b.Complete)
    (z : ¬s.Live 0) (k : ℕ) (i : b.index) :
    (Plan.test (s.withSym ∅) p e b hb).label k i := by
  change (b.test (Plan.choice (s.withSym ∅) m (level ι N p k) (s.nn _))).label 0 i
  rw [Plan.off _ _ _ (show ¬(s.withSym ∅).Live (level ι N p k) from
    fun a => z (s.live_mono (Nat.zero_le _) a))]
  apply f
  intro j U x _ y _
  exact ⟨fun _ h => False.elim h,fun _ h => False.elim h⟩

end HaefligerThurston.Fourier.Center
