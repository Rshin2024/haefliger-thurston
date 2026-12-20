import TransportCore.WallSolver

/-! Lift every homogeneous cycle over the lower-degree generators,
using only the chosen section and the finite kernel contraction. -/
noncomputable section
namespace FiniteOrderTools.Wall
open Finsupp
variable {A : Type} [Ring A] {I : Type}

open FiniteOrderTools.Refinement
variable {R : Type} [Ring R] {D : DGA A} {C : DGA R}
    {L : Shape D} {M : Shape C} {h : I → ℕ} {n r : ℕ} {z : I →₀ A}
    {g : I → I →₀ A}


namespace Split
variable {φ : Map L M} (b : Split φ) {u : I → I →₀ R}

def repair (h : I → ℕ) (g : I → I →₀ A) (r : ℕ) : (I →₀ R) →+ (I →₀ A) :=
  b.sectionOp - (b.solve h g r).comp ((total D h g).comp b.sectionOp)

lemma repair_value (h : I → ℕ) (g : I → I →₀ A) (r : ℕ) (t : I →₀ R) :
    b.repair h g r t = b.sectionOp t - b.solve h g r (total D h g (b.sectionOp t)) := rfl

theorem projects (h : I → ℕ) (g : I → I →₀ A) (r : ℕ) (t : I →₀ R) :
    φ.send (b.repair h g r t) = t := by
  rw [repair_value,map_sub,solve_project,section_send,sub_zero]

theorem repair_low (dg : Decreases h g) {t : I →₀ R} (a : t ∈ low R h r) :
    b.repair h g r t ∈ low A h r := by
  have s := b.section_low a
  rw [repair_value]
  exact (low A h r).sub_mem s (b.solve_low (total_low D dg s) dg _)

theorem repair_grade (dg : Decreases h g) (wg : Weights L h g) {t : I →₀ R}
    (a : t ∈ graded M h n) (r : ℕ) : b.repair h g r t ∈ graded L h n := by
  have s := b.section_graded a
  rw [repair_value]
  cases n with
  | zero => rw [total_bottom dg s,map_zero,sub_zero];exact s
  | succ n =>
    exact (graded L h _).sub_mem s (b.solve_graded (total_graded dg wg s) dg wg _)

theorem repair_cycle (dg : Decreases h g) (wg : Weights L h g)
    (e : ∀ i, h i < r → φ.send (g i) = u i) (p : Flat D h g r)
    {t : I →₀ R} (a : t ∈ low R h r) (v : total C h u t = 0) :
    total D h g (b.repair h g r t) = 0 := by
  have s := b.section_low a
  have k : φ.send (total D h g (b.sectionOp t)) = 0 := by
    rw [φ.send_total e s,b.section_send,v]
  rw [repair_value,map_sub,b.solve_kernel dg wg e p (total_low D dg s) k (total_sq dg wg p s),
    sub_self]

end Split
end FiniteOrderTools.Wall
