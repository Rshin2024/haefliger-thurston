import WallStageFirst
import FourierCenterControl

/-! One more power of the formal parameter. -/
noncomputable section
namespace HaefligerThurston.Fourier.Center
open Smooth Prefix Prefix.Graded Prefix.Torus Wall Wall.Tuples
open HaefligerThurston.Refinement.Tuples
variable {ι : Type} [Fintype ι] [DecidableEq ι] {H : Radius} {n m N p r k M : ℕ}

namespace StageData
variable (U : StageData ι H n) (b : UpperBlock ι H n) (hb : b.Valid (stages ι H (n+1)))

def fiber (t : ℝ) := (coords b t).relative b.con

include hb in
theorem price (s : Schedule ι H N) (p : ℕ) (e : n+1 ≤ N) (h : H.val ≤ M) :
    Relative.Efficient (fiber b s.t) (U.test s p (Nat.le_of_succ_le e))
      (Plan.test s p e b hb) M p (perLayer ι N p) := by
  have v : (coords b s.t).Control b.con (Plan.test s p e b hb)
      (U.test s p (Nat.le_of_succ_le e)).cloud p (Center.height ι H (n+1) p)
      (width ι H (n+1) p) (Test.rowFactor (p+1)) := by
    rw [U.clouds]
    exact Plan.control s p e b hb
  exact Relative.efficient v (width_le ι p e h)

def advance : StageData ι H (n+1) where
  index := U.index × b.index
  height := Tensor.ht U.height b.size
  assigned j := U.assigned j.1 ∪ axes b j.2
  rank j := (Finset.card_union_le _ _).trans (Nat.add_le_add (U.rank j.1) (axes_rank b j.2))
  size N e j k u := (Finset.mem_union.mp u).elim
    (U.size N (Nat.le_of_succ_le e) j.1 k) (axes_norm b j.2 e k)
  X t := (fiber b t).matrix (U.X t)
  base t := (fiber b t).mark _ (U.base t)
  fill t := (fiber b t).fill (U.fill t)
  test s p e := Relative.joint (U.test s p (Nat.le_of_succ_le e)) (Plan.test s p e b hb)
  clouds _ _ _ := rfl
  symm s p e k j := by
    dsimp only [Relative.joint]
    rw [U.symm,Plan.label_iff s p e b hb,Supports.union]
    exact and_and_and_comm
  root s p e k :=
    ⟨U.root s p (Nat.le_of_succ_le e) k,Plan.rooted s p e b hb k⟩
  rows s p e M h :=
    ((price U b hb s p e h).uniform (U.rows s p (Nat.le_of_succ_le e) M h)
      (U.fast s p (Nat.le_of_succ_le e) M h)).1
  fast s p e M h :=
    ((price U b hb s p e h).uniform (U.rows s p (Nat.le_of_succ_le e) M h)
      (U.fast s p (Nat.le_of_succ_le e) M h)).2

end StageData
end HaefligerThurston.Fourier.Center
