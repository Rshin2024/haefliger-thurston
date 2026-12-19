import DiagramLiftCycle

/-! Lifting the link from one stage of the tower to the next.
All coefficient identities hold modulo the constant translations,
and the projection equations hold before this quotient. -/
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
variable (s : Split φ)

variable (F : Arrow X Y) {u : I →₀ R} {v b : J →₀ R}

lemma arrow_height (a : x ∈ low A h r) : F.apply x ∈ low A l r := by
  apply column_mem
  intro i p
  rw [Arrow.apply_col]
  exact act_low _ (low_mono (low_iff.mp a _ p) (depth (F.deg i)))

def gap (n : ℕ) (u : I →₀ R) (v b : J →₀ R) :=
  s.liftCycle Y n v - F.apply (s.liftCycle X n u) - Y.d (s.sectionOp b)

def liftLink (n : ℕ) (u : I →₀ R) (v b : J →₀ R) :=
  s.sectionOp b + (s.sweep Y).walk (n+1) (s.gap F n u v b)

lemma link_evaluates (n : ℕ) (u : I →₀ R) (v b : J →₀ R) :
    φ.send (s.liftLink F n u v b) = b := by
  rw [liftLink,map_add,walk_pass,section_send,add_zero]

lemma gap_grade (a : u ∈ graded M h n) (c : v ∈ graded M l n)
    (t : b ∈ graded M l (n+1)) : s.gap F n u v b ∈ graded L l n :=
  AddSubgroup.sub_mem _ (AddSubgroup.sub_mem _ (s.cycle_grade Y c)
    (F.grade (s.cycle_grade X a))) (Y.grade (s.section_graded t))

lemma link_grade (a : u ∈ graded M h n) (c : v ∈ graded M l n)
    (t : b ∈ graded M l (n+1)) : s.liftLink F n u v b ∈ graded L l (n+1) :=
  AddSubgroup.add_mem _ (s.section_graded t) (s.walk_degree Y _ (s.gap_grade F a c t))

lemma link_height (a : u ∈ low R h r) (c : v ∈ low R l r)
    (t : b ∈ low R l r) (n : ℕ) : s.liftLink F n u v b ∈ low A l r := by
  have z := s.section_low t
  apply AddSubgroup.add_mem _ z
  apply s.walk_height
  exact AddSubgroup.sub_mem _ (AddSubgroup.sub_mem _ (s.cycle_height _ c _)
    (arrow_height F (s.cycle_height _ a _))) (total_low _ Y.small z)

end Split
end HaefligerThurston.Wall
