import WallAssemble

/-! Integral contraction on the entire graded direct sum. -/
noncomputable section
namespace HaefligerThurston.Wall
open Finsupp HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open Tuples Tuples.Tensor
variable {G I : Type} [Monoid G] {h : I → ℕ} {n m p k r v t M : ℕ}
    {X : Matrix (shape G) h} {x : Col I G}
namespace Mark
variable (a : Mark X) (u : X.Filler)


def assemble := Coords.byDegree h (a.partialH u)

lemma assemble_val (v : x ∈ graded (shape G) h n) :
    a.assemble u x = a.partialH u n x := Coords.byDegree_val _ v

lemma assemble_degree (v : x ∈ graded (shape G) h n) :
    a.assemble u x ∈ graded (shape G) h (n+1) := by
  rw [a.assemble_val u v];exact a.deg_partial u v

lemma assemble_grade (v : x ∈ graded (shape G) h n) :
    X.d (a.assemble u x) + a.assemble u (X.d x) = a.reduce x := by
  rw [a.assemble_val u v]
  cases n with
  | zero =>
    rw [a.base_partial u v,show X.d x = 0 from total_bottom X.small v,map_zero,add_zero]
  | succ n =>
    have t : X.d x ∈ graded (shape G) h n := X.grade v
    rw [a.assemble_val u t,a.upper_partial u v,a.reduce_val,a.eps_positive v,zero_smul,sub_zero]

lemma assemble_equation (x : Col I G) :
    X.d (a.assemble u x) + a.assemble u (X.d x) = a.reduce x := by
  apply sub_eq_zero.mp
  change x ∈ (X.d.comp (a.assemble u) + (a.assemble u).comp X.d - a.reduce).ker
  apply Coords.graded_all (h:=h)
  intro n z e
  exact sub_eq_zero.mpr (a.assemble_grade u e)

def contract : Contraction a where
  H := a.assemble u
  base := by rw [a.assemble_val u a.base_gr,low_val,reduce_base,map_zero]
  degree := a.assemble_degree u
  contraction := a.assemble_equation u

end Mark
end HaefligerThurston.Wall
