import WallCenterLoss

/-! A linear contraction of the central kernel with explicit width. -/
noncomputable section
namespace HaefligerThurston.Wall.Tuples
open Finsupp HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples Tensor
variable {Z B G I J : Type} [Monoid Z] [Monoid B] [Monoid G]
    {h : I → ℕ} {l : J → ℕ} {n m k p r q : ℕ}

namespace Coords
variable {C : Coords Z B G} {X : Matrix (shape Z) h} {s : Mark X}
    {A : Contraction s} {x : Col I Z} {y : Normal B} {z : Col I G}
open SplitColumns
variable {V : Type} [AddCommGroup V]

variable {S : Test I G} {D : Cluster B} {T : Test I Z} {w f : ℕ}

variable {U : Set G} {a : B} {i : I} {u : Normal Z}

namespace Control
open Test
variable (c : C.Control A S D p r w f)
include c

lemma outside : S.lifts (move h C.project (C.extendMatrix X) (C.closed X)) p (verticalCost p) :=
  fun _ _ _ e _ a => c.outer_many e a

lemma inside : S.lifts (C.initial A) p (innerCost p w) :=
  fun _ _ _ e _ a => c.h0_many e a

def rate (p f w : ℕ) := nodePass p f + nodePass p f * passCost p f (innerCost p w) (p+1)

theorem cost (e : n ≤ p) (a : S.list h k n m z) :
    S.list h (k+6*(p+1)) (n+1) (m*rate p f w) (C.homotopy A z) := by
  have g := list_grade a
  have t := stop_low _ _ _ (C.closed X) (low_mono (Nat.succ_le_succ e) (depth g))
  rw [homotopy,Retreat.carry_apply,Retreat.homotopy_eq _ t,Retreat.retract_eq _ t,
    rate,Nat.mul_add m,←mul_assoc m]
  obtain ⟨j,l⟩ := walk_loss c.outside c.rows e a (p+1)
  rw [inner_val _ _ (list_grade j)]
  apply Terms.add (raise (show k+3*(p+1) ≤ k+6*(p+1) by omega) l)
  exact raise_cost (by omega) (Nat.mul_le_mul_left _
    (pass_mono _ _ _ (Nat.succ_le_succ e))) (walk_loss c.inside c.rows e j (n+1)).2

end Control
end Coords
end HaefligerThurston.Wall.Tuples
