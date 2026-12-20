import TransportCore.DiagramAssociative
import TransportCore.WallGrid

/-! Product, differential and vertex projection on the graded ring. -/
noncomputable section
namespace FiniteOrderTools.Diagram
variable {X Y Z V : Type} {n m k : ℕ}

variable {G A : Type} [Monoid G] [Monoid A] {π : G →* A}

open FiniteOrderTools.Refinement FiniteOrderTools.Refinement.Tuples


scoped instance chainRing (π : G →* A) : Ring (Chains π) where
  one := vertex π 1
  mul x y := shuffle π x y
  one_mul := one_left
  mul_one := one_right
  mul_assoc := prod_assoc
  zero_mul x := map_zero (rightMul π x)
  mul_zero x := map_zero _
  left_distrib x y z := map_add (shuffle π x) y z
  right_distrib x y z := map_add (rightMul π z) x y

lemma times (F : Family π X) (x : Normal X) (H : Family π Y) (y : Normal Y) :
    draw F x * draw H y = draw (F.join H) (pair x y) := shuffle_draw _ _ _ _

lemma projection_times (x y : Chains π) : P π (x*y) = P π x * P π y := by
  induction x using Diagram.induction with
  | zero => simp
  | add _ _ ih ik => simp only [add_mul,map_add,ih,ik]
  | neg _ ih => simp only [neg_mul,map_neg,ih]
  | init n F =>
    induction y using Diagram.induction with
    | zero => simp
    | add _ _ ih ik => simp only [mul_add,map_add,ih,ik]
    | neg _ ih => simp only [mul_neg,map_neg,ih]
    | init m H =>
      rw [times,vertex_draw,vertex_draw,vertex_draw]
      change _ = product _ _
      rw [product,pair_natural,induced_comp];rfl

lemma projection_point (g : G) : P π (vertex π g) = simplex [g] := by
  rw [vertex,vertex_draw,induced_simplex];rfl

lemma whole_grade (n : ℕ) : simplex (whole (n+1)) ∈ level (Fin (n+1)) n :=
  simplex_grade List.length_ofFn

lemma pair_twist {a : Normal X} {b : Normal Y}
    (g : a ∈ level X n) (t : b ∈ level Y m) :
    twist _ (pair a b) = pair (twist _ a) (twist _ b) := by
  rw [twist_grade (pair_level g t),twist_grade g,twist_grade t,sign_add,
    Wall.signed_first,sign_natural _ (pair a)]

end FiniteOrderTools.Diagram
