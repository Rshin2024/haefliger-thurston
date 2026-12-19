import DiagramComparisonCost

/-! Cost per sweep and the two lifted operators in coinvariants. -/
noncomputable section
namespace HaefligerThurston.Wall
open Finsupp HaefligerThurston.Refinement
variable {I J K : Type} {A R : Type} [Ring A] [Ring R]
    {D : DGA A} {C : DGA R} {L : Shape D} {M : Shape C}
    {φ : Map L M} {h : I → ℕ} {l : J → ℕ} {n m r : ℕ}
    {X : Matrix L h} {Y : Matrix L l} {X' : Matrix M h} {Y' : Matrix M l}
    {x : I →₀ A} {y : J →₀ A} {g : I → J →₀ A}

open HaefligerThurston.Refinement.Tuples (Terms)
variable {k p q j t v d : ℕ}
namespace Pool
variable {P : Price} {V : Pool P D} {U : Pool P C} {B : Labels h p}
    {E : Labels l p} {s : Split φ} {F : Arrow X' Y'}


def descentCost (v n : ℕ) := n*(v+7)
def cycleCost (v p : ℕ) := 1+v+3+descentCost v (p+1)+1

namespace Cover
variable (c : Cover s V U) (d' : V.rows B X.row v)

include c d'

lemma drift (a : V.packet B k x) :
    V.packet B (k+(v+6)) ((s.sweep X).q x) := by
  rw [Split.sweep_val,Matrix.d,show k+(v+6)=k+v+4+1+1 by omega]
  have q := c.vertical_safe (total_safe d' a)
  exact packet_sub (packet_sub (widen (by omega) a)
    (widen (by omega) (total_safe d' (c.vertical_safe a)))) (widen (by omega) q)

theorem descent (a : V.packet B k x) (n : ℕ) :
    V.packet B (k+descentCost v n) ((s.sweep X).step n x) ∧
    V.packet B (k+descentCost v n) ((s.sweep X).walk n x) := by
  induction n with
  | zero =>
    rw [Retreat.step_zero,Retreat.walk_zero,descentCost,zero_mul,add_zero]
    exact ⟨a,packet_zero ..⟩
  | succ n ih =>
    rw [Retreat.step_succ,Retreat.walk_succ,show k+descentCost v (n+1) =
      k+descentCost v n+(v+6)+1 by unfold descentCost;rw [Nat.succ_mul];omega]
    exact ⟨widen (by omega) (c.drift d' ih.1),packet_add (widen (by omega) ih.2)
      (widen (by omega) (c.vertical_safe ih.1))⟩

theorem cycle {z : I →₀ R} (a : U.packet B k z) (e : n ≤ p) :
    V.packet B (k+cycleCost v p) (s.liftCycle X n z) := by
  have q := c.lift_safe a
  have u := (c.descent d' (total_safe d' q) (n+1)).2
  have r : descentCost v (n+1) ≤ descentCost v (p+1) := Nat.mul_le_mul_right _ (Nat.succ_le_succ e)
  rw [Split.liftCycle,Matrix.d,cycleCost,←add_assoc]
  exact packet_sub (widen (by omega) q) (widen (by omega) u)

end Cover
end Pool
end HaefligerThurston.Wall
