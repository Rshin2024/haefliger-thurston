import DiagramPrices

/-! Uniform finite cost for lifting a comparison. The cost only
uses the height and the three input row costs. -/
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


namespace Cover
variable (c : Cover s V U) (a : U.sends B E F.row t)
    (b : V.rows B (s.lifted X').row v) (f : V.rows E (s.lifted Y').row v)
include c a b f

lemma gap (u : V.sends B E g d) (i : I) (e : B.ok k i) :
    V.packet E (k+gapCost t v d) (s.discrepancy F g i) := by
  have q := c.lift_safe (a k i e)
  have h := total_safe f q
  have z := application u (b k i e)
  rw [Split.discrepancy,Matrix.d,gapCost,show k+(t+v+d+6)=k+t+v+d+5+1 by omega]
  exact packet_sub (widen (by omega) h) (widen (by omega) z)

lemma repair_compatible (u : V.sends B E g d) :
    V.sends B E (s.repairArrow F g) (repairArrowCost t v d p) := by
  intro k i e
  have w := c.solve_safe f (c.gap a b f u i e) (h i)
  have j := solveCost_mono v (B.height e)
  rw [Split.repairArrow,repairArrowCost,←add_assoc]
  apply packet_sub
  · exact widen (by unfold gapCost;omega) (c.lift_safe (a k i e))
  · exact widen (by omega) w

theorem grow (n : ℕ) :
    V.sends B E (s.growing F n) (growthCost t v p n) := by
  induction n with
  | zero => intro k i _;rw [Split.growing];exact packet_zero ..
  | succ n ih =>
    intro k i h
    rw [Split.growth,growthCost]
    split
    · exact widen (Nat.add_le_add_left (le_max_right _ _) _) (c.repair_compatible a b f ih k i h)
    · exact widen (Nat.add_le_add_left (le_max_left _ _) _) (ih k i h)

theorem lift_map :
    V.sends B E (s.liftArrow F).row (growthCost t v p (p+1)) := by
  intro k i e
  exact widen (Nat.add_le_add_left (growth_mono t v p (Nat.succ_le_succ (B.height e))) _)
    (c.grow a b f (h i+1) k i e)

end Cover
end Pool
end HaefligerThurston.Wall
