import DiagramRelative

/-! Preserve a bound on generator heights while lifting a cycle. -/
noncomputable section
namespace HaefligerThurston.Wall
open Finsupp HaefligerThurston.Refinement
variable {I J K : Type} {A R : Type} [Ring A] [Ring R]
    {D : DGA A} {C : DGA R} {L : Shape D} {M : Shape C}
    {φ : Map L M} {h : I → ℕ} {l : J → ℕ} {n m r : ℕ}
    {X : Matrix L h} {Y : Matrix L l} {X' : Matrix M h} {Y' : Matrix M l}
    {x : I →₀ A} {y : J →₀ A} {g : I → J →₀ A}

variable {G : Type} [Monoid G] {μ : G →* A} {ν : G →* R}

namespace Split
variable (s : Split φ) (X : Matrix L h)

variable {z : I →₀ R}

lemma step_height (a : x ∈ low A h r) (k : ℕ) :
    (s.sweep X).step k x ∈ low A h r := by
  induction k with
  | zero => exact a
  | succ k ih =>
    rw [Retreat.step_succ,sweep_val]
    exact AddSubgroup.sub_mem _ (AddSubgroup.sub_mem _ ih
      (total_low _ X.small (s.vertical_low ih))) (s.vertical_low (total_low _ X.small ih))

lemma walk_height (a : x ∈ low A h r) (k : ℕ) :
    (s.sweep X).walk k x ∈ low A h r := by
  induction k with
  | zero => rw [Retreat.walk_zero];exact AddSubgroup.zero_mem _
  | succ k ih =>
    rw [Retreat.walk_succ]
    exact AddSubgroup.add_mem _ ih (s.vertical_low (s.step_height X a k))

def liftCycle (n : ℕ) (z : I →₀ R) :=
  s.sectionOp z - (s.sweep X).walk (n+1) (X.d (s.sectionOp z))

lemma cycle_evaluates (n : ℕ) (z : I →₀ R) : φ.send (s.liftCycle X n z) = z := by
  rw [liftCycle,map_sub,walk_pass,section_send,sub_zero]

lemma cycle_height (a : z ∈ low R h r) (n : ℕ) : s.liftCycle X n z ∈ low A h r := by
  have u := s.section_low a
  exact AddSubgroup.sub_mem _ u (s.walk_height X (total_low _ X.small u) _)

lemma cycle_grade (a : z ∈ graded M h n) : s.liftCycle X n z ∈ graded L h n := by
  have t := s.section_graded a
  rw [liftCycle]
  cases n with
  | zero => rw [Matrix.d,total_bottom X.small t,map_zero,sub_zero];exact t
  | succ n => exact AddSubgroup.sub_mem _ t (s.walk_degree X _ (X.grade t))

end Split

namespace Balanced
variable {s : Split φ} (w : Balanced s μ ν) (p : X.Port X' φ) {z : I →₀ R}
include p w

lemma cycle (a : z ∈ graded M h n) (e : X'.d z ∈ rel ν I) :
    X.d (s.liftCycle X n z) ∈ rel μ I := by
  have l := total_low D X.small (depth (s.section_graded a))
  have k : φ.send (X.d (s.sectionOp z)) ∈ rel ν I := by
    rw [X.passes _ _ p,s.section_send];exact e
  rw [Split.liftCycle,map_sub]
  exact w.relative p (x:=X.d (s.sectionOp z)) l (by rw [X.square];exact AddSubgroup.zero_mem _) k

end Balanced
end HaefligerThurston.Wall
