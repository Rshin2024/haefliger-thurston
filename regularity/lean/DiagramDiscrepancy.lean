import DiagramArrowMap

/-! A generator's tentative comparison and the cycle obstructing its
compatibility with the differentials. -/
noncomputable section
namespace HaefligerThurston.Wall
open Finsupp HaefligerThurston.Refinement
variable {I J K : Type} {A R : Type} [Ring A] [Ring R]
    {D : DGA A} {C : DGA R} {L : Shape D} {M : Shape C}
    {φ : Map L M} {h : I → ℕ} {l : J → ℕ} {n m r : ℕ}
    {X : Matrix L h} {Y : Matrix L l} {X' : Matrix M h} {Y' : Matrix M l}
    {x : I →₀ A} {y : J →₀ A} {g : I → J →₀ A}

namespace Split
variable (s : Split φ) (F : Arrow X' Y')


def discrepancy (g : I → J →₀ A) (i : I) :=
  (s.lifted Y').d (s.sectionOp (F.row i)) - applyRows g ((s.lifted X').row i)

def repairArrow (g : I → J →₀ A) (i : I) :=
  s.sectionOp (F.row i) -
    s.solve l (s.lifted Y').row (h i) (s.discrepancy F g i)

lemma port (X' : Matrix M h) : (s.lifted X').Port X' φ := s.lifted_projects X'

lemma project_arrow (g : I → J →₀ A) (i : I) :
    φ.send (s.repairArrow F g i) = F.row i := by
  rw [repairArrow,map_sub,solve_project,section_send,sub_zero]

lemma discrepancy_grade (dg : SameDegree L h l g) (i : I) :
    s.discrepancy F g i ∈ graded L l (h i-1) :=
  AddSubgroup.sub_mem _ ((s.lifted Y').grade (s.section_graded (F.deg i)))
    (applyGrade dg ((s.lifted X').homogeneous i))

lemma discrepancy_zero (g : I → J →₀ A) {i : I} (t : h i = 0) :
    s.discrepancy F g i = 0 := by
  have a := (s.lifted X').small i
  have b := s.section_graded (F.deg i)
  rw [t] at a b
  rw [discrepancy,Matrix.d,total_bottom (s.lifted Y').small b,low_zero a,map_zero,sub_zero]

lemma arrow_degree (dg : SameDegree L h l g) (i : I) :
    s.repairArrow F g i ∈ graded L l (h i) := by
  rw [repairArrow]
  by_cases t : h i = 0
  · rw [discrepancy_zero _ _ _ t,map_zero,sub_zero];exact s.section_graded (F.deg i)
  have d := s.solve_graded (s.discrepancy_grade F dg i)
    (s.lifted Y').small (s.lifted Y').homogeneous (h i)
  rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr t)] at d
  exact AddSubgroup.sub_mem _ (s.section_graded (F.deg i)) d

end Split
end HaefligerThurston.Wall
