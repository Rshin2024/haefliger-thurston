import DiagramCover
import DiagramLiftLink

/-! Occurrence bounds for maps between different column modules. -/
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


def sends (V : Pool P D) (B : Labels h p) (E : Labels l p) (g : I → J →₀ A) (q : ℕ) :=
  ∀ k i, B.ok k i → V.packet E (k+q) (g i)

lemma application (u : V.sends B E g q) (a : V.packet B k x) :
    V.packet E (k+q+2) (applyRows g x) := by
  have e : k ≤ k+q+1 := by omega
  apply Terms.enlarge _ ((Nat.mul_le_mul_right _ (P.mono e)).trans (P.times _))
  apply Terms.map a
  rintro _ ⟨i,z,b,c,rfl⟩
  rw [applyOne]
  exact Terms.relax (post (u _ _ b) (V.weaken (by omega) c))
    (fun _ => cell_raise (Nat.le_succ _))

lemma arrow (F : Arrow X Y) (u : V.sends B E F.row q) (a : V.packet B k x) :
    V.packet E (k+q+2) (F.apply x) := application u a

def gapCost (t v d : ℕ) := t+v+d+6
def repairArrowCost (t v d p : ℕ) := gapCost t v d + solveCost v p + 1

def growthCost (t v p : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => max (growthCost t v p n) (repairArrowCost t v (growthCost t v p n) p)

lemma growth_mono (t v p : ℕ) : Monotone (growthCost t v p) :=
  monotone_nat_of_le_succ fun i => by rw [growthCost];exact le_max_left _ _

end Pool
end HaefligerThurston.Wall
