import TransportCore.WallMeter

/-! Uniform costs depend only on the height and the old row cost.
There is no maximum on the number of generators. -/
noncomputable section
namespace FiniteOrderTools.Wall
open Finsupp
variable {A : Type} [Ring A] {I : Type}

open FiniteOrderTools.Refinement
variable {R : Type} [Ring R] {D : DGA A} {C : DGA R}
    {L : Shape D} {M : Shape C} {h : I → ℕ} {n r : ℕ} {z : I →₀ A}
    {g : I → I →₀ A}


open FiniteOrderTools.Refinement.Tuples (Terms)
variable {k j t p q : ℕ}

namespace Pool
variable {P : Price} {V : Pool P D} {U : Pool P C} {B : Labels h p}
    {φ : Map L M} {b : Split φ} {X : Matrix L h} {Y : Matrix M h} 

def solveCost (q t : ℕ) := t*(q+6)

def repairCost (q t : ℕ) := q + 5 + solveCost q t

def stageCost (q : ℕ) : ℕ → ℕ
  | 0 => 0
  | t+1 => max (stageCost q t) (q + repairCost (stageCost q t) t)

lemma stageCost_mono (q : ℕ) : Monotone (stageCost q) :=
  monotone_nat_of_le_succ fun i => by rw [stageCost]; exact le_max_left _ _

namespace Cover
variable (c : Cover b V U)
include c

lemma solve_safe (d : V.rows B g q) (a : V.packet B k z) (t : ℕ) :
    V.packet B (k+solveCost q t) (b.solve h g t z) := by
  induction t generalizing z k with
  | zero => rw [Split.solve,AddMonoidHom.zero_apply];exact packet_zero ..
  | succ t ih =>
    rw [Split.step_value,show k+solveCost q (t+1)=k+(q+5)+solveCost q t+1 by
      unfold solveCost;rw [Nat.succ_mul];omega]
    exact packet_add (widen (by omega) (c.vertical_safe a)) (ih (c.remain_safe d a))

lemma repair_safe (d : V.rows B g q) {y : I →₀ R} (a : U.packet B k y) (t : ℕ) :
    V.packet B (k+repairCost q t) (b.repair h g t y) := by
  have e := c.lift_safe a
  rw [Split.repair_value,show k+repairCost q t = k+1+q+3+solveCost q t+1 by
    unfold repairCost;omega]
  exact packet_sub (widen (by omega) e) (c.solve_safe d (total_safe d e) t)

theorem stage_safe (d : U.rows B Y.row q) (t : ℕ) :
    V.rows B (b.stage Y t) (stageCost q t) := by
  induction t with
  | zero => intro k i _;rw [Split.stage];exact packet_zero ..
  | succ t ih =>
    intro k i a
    rw [Split.stage,stageCost]
    dsimp only
    split
    · exact widen (by omega) (c.repair_safe ih (d _ _ a) t)
    · exact widen (by omega) (ih k i a)

theorem lift_rows (d : U.rows B Y.row q) :
    V.rows B (b.lifted Y).row (stageCost q (p+1)) := by
  intro k i a
  exact widen (Nat.add_le_add_left (stageCost_mono q (Nat.succ_le_succ (B.height a))) _)
    (c.stage_safe d (h i+1) k i a)

end Cover
end Pool
end FiniteOrderTools.Wall
