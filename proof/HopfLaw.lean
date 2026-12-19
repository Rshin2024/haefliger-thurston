import HopfMaps

/-!
# Group construction from associativity alone

The two unit laws and the inversion formula follow from the bracket
shape. Consequently an associative truncated BCH polynomial gives
all the stage data on the underlying Lie algebra.
-/

noncomputable section
namespace HaefligerThurston.Hopf

def AssociativeOn (ts : Terms) (L : Type) [LieRing L] [LieAlgebra ℚ L] :=
  ∀ x y z : L, law ts (law ts x y) z = law ts x (law ts y z)

structure Exp (ts : Terms) (L : Type) [LieRing L] [LieAlgebra ℚ L]
    (h : AssociativeOn ts L) where
  log : L

namespace Exp
variable {ts : Terms} {L : Type} [LieRing L] [LieAlgebra ℚ L] (h : AssociativeOn ts L)

instance : Group (Exp ts L h) where
  mul x y := ⟨law ts x.log y.log⟩
  one := ⟨0⟩
  inv x := ⟨-x.log⟩
  mul_assoc x y z := congrArg Exp.mk (h x.log y.log z.log)
  one_mul x := congrArg Exp.mk ((law_add (zero_lie x.log) ts).trans (zero_add _))
  mul_one x := congrArg Exp.mk ((law_add (lie_zero x.log) ts).trans (add_zero _))
  inv_mul_cancel x := congrArg Exp.mk ((law_add (show ⁅-x.log,x.log⁆ = 0 by
    rw [neg_lie,lie_self,neg_zero]) ts).trans (neg_add_cancel _))

def stage : Stage ts L (Exp ts L h) where
  exp := ⟨Exp.mk,Exp.log,fun _ => rfl,fun _ => rfl⟩
  product _ _ := rfl

/-- Evaluate a free word in the chosen Lie-polynomial law, retaining
its logarithmic coordinate. -/
def eval (w : FreeGroup L) : L := (FreeGroup.lift (stage h).exp w).log

@[simp] lemma eval_of (x : L) : eval h (FreeGroup.of x) = x := by
  rw [eval,FreeGroup.lift_apply_of]
  rfl

@[simp] lemma eval_one : eval h 1 = 0 := by rw [eval,map_one]; rfl

@[simp] lemma eval_mul (u v : FreeGroup L) : eval h (u*v) = law ts (eval h u) (eval h v) := by
  rw [eval,map_mul]
  rfl

@[simp] lemma eval_inv (u : FreeGroup L) : eval h u⁻¹ = -eval h u := by
  rw [eval,map_inv]
  rfl

end Exp
end HaefligerThurston.Hopf
