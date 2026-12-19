import DiagramCycleCost

/-! Quantitative bound on the connecting chain in the telescope. -/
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


def linkCost (v t p : ℕ) := cycleCost v p+t+4+descentCost v (p+1)+1
def outputCost (d p : ℕ) :=
  let v := stageCost d (p+1)
  let t := growthCost d v p (p+1)
  d+v+t+cycleCost v p+linkCost v t p

namespace Cover

variable (c : Cover s V U) (a : V.rows B X.row v) (b : V.rows E Y.row v)
    {f : Arrow X Y} (e : V.sends B E f.row t)
    {z : I →₀ R} {y u : J →₀ R}
include c a b e

lemma difference (g : U.packet B k z) (q : U.packet E k y)
    (w : U.packet E k u) (l' : n ≤ p) :
    V.packet E (k+cycleCost v p+t+4) (s.gap f n z y u) := by
  have g' := c.cycle a g l'
  have u' := arrow f e g'
  have w' := total_safe b (c.lift_safe w)
  rw [Split.gap,Matrix.d]
  exact packet_sub (packet_sub (widen (by omega) (c.cycle b q l')) u')
    (widen (by unfold cycleCost;omega) w')

theorem link (g : U.packet B k z) (q : U.packet E k y)
    (w : U.packet E k u) (l' : n ≤ p) :
    V.packet E (k+linkCost v t p) (s.liftLink f n z y u) := by
  have h := (c.descent b (c.difference a b e g q w l') (n+1)).2
  have r : descentCost v (n+1) ≤ descentCost v (p+1) :=
    Nat.mul_le_mul_right _ (Nat.succ_le_succ l')
  rw [Split.liftLink,linkCost,←add_assoc]
  exact packet_add (widen (by omega) (c.lift_safe w)) (widen (by omega) h)

end Cover
end Pool
end HaefligerThurston.Wall
