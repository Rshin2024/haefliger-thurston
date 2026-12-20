import TransportCore.WallRates

/-! Bounds for linear primitives through either side of a split projection. -/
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

def upCost (q j p : ℕ) := j + q + 7 + solveCost q p

def downCost (q j p : ℕ) := repairCost q p + j + 1

lemma solveCost_mono (q : ℕ) (e : t ≤ p) : solveCost q t ≤ solveCost q p :=
  Nat.mul_le_mul_right _ e

lemma repairCost_mono (q : ℕ) (e : t ≤ p) : repairCost q t ≤ repairCost q p :=
  Nat.add_le_add_left (solveCost_mono q e) _

namespace Cover
variable (c : Cover b V U)
include c

set_option maxHeartbeats 420000 in
theorem up_fast (e : X.Port Y φ) (d : V.rows B X.row q) {u : Y.Filler} (f : U.fast B Y u j) :
    V.fast B X (b.up e u) (upCost q j p) := by
  intro n l k z a v
  have s : V.packet B (k+1+j+1) (b.seed u n z) :=
    by rw [Split.seed_value]; exact c.lift_safe (f n l _ _ (φ.send_graded a) (c.send_safe v))
  have r : V.packet B (k+1+j+1+q+3+1) (b.leftover X u n z) :=
    by rw [Split.leftover_val,Matrix.d]; exact packet_sub (widen (by omega) v) (total_safe d s)
  have w := c.solve_safe d r (n+1)
  have o := solveCost_mono (t:=n+1) q l
  unfold upCost
  have v' := packet_add
    (widen (show k+1+j+1 ≤ k+1+j+1+q+3+1+solveCost q (n+1) by omega) s) w
  simp only [Split.up,AddMonoidHom.add_apply,AddMonoidHom.comp_apply]
  exact widen (by omega) v'

theorem down_fast (e : X.Port Y φ) (d : V.rows B X.row q) {u : X.Filler} (f : V.fast B X u j) :
    U.fast B Y (b.down e u) (downCost q j p) := by
  intro n l k z a v
  have s := c.repair_safe d v (n+1)
  have t := f n l _ _ (b.repair_grade X.small X.homogeneous a (n+1)) s
  have o := repairCost_mono (t:=n+1) q l
  unfold downCost
  simp only [Split.down,AddMonoidHom.comp_apply]
  exact widen (by omega) (c.send_safe t)

end Cover
end Pool
end FiniteOrderTools.Wall
