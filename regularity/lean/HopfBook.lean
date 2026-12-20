import HopfRule

/-!
# The five finite types of bounded block transition

A context consists of an arbitrary untouched prefix and suffix outside
the two lists in `Uses`. No padding or permutation has been performed.
-/

noncomputable section
namespace HaefligerThurston.Hopf.Rewrite
open Summation
open scoped commutatorElement

structure Book where
  w : ℕ
  d : ℕ
  J : ℕ
  K : ℕ
  start : Rule
  carry : Rule
  stop : Rule
  right : Rule
  left : Rule

def Book.rules (B : Book) := [B.start,B.carry,B.stop,B.right,B.left]

def Book.FiniteVars (B : Book) : Prop := ∀ r ∈ B.rules, Finite r.Alphabet

def Book.block (B : Book) := 2 + 8*B.d

variable {G : Type} [Group G]

/-- All equalities of lists use concatenation on the nose. A bounds
auxiliary variables, Next the factors returned to the next principal
row, and M the already collected mixed pairs. -/
structure Run (B : Book) (A Next : G → Prop) (M : G × G → Prop)
    (active : G → G → G → Prop) (S : G → Word G) : Prop where
  width : ∀ p, (S p).length = B.w
  start : ∃ l : Word G, l.length = B.d ∧ (∀ e ∈ l, M e) ∧ Uses B.start A [] (l ++ S 1)
  carry : ∀ p x y, active p x y →
    ∃ l : Word G, l.length = B.block ∧ (∀ e ∈ l, M e) ∧
      Uses B.carry A (S p ++ [(x,y)]) (l ++ S (p*⁅x,y⁆))
  stop : ∃ l : Word G, l.length = B.d ∧ (∀ e ∈ l, M e) ∧ Uses B.stop A (S 1) l
  remove : ∀ e, M e → ∃ l : Word G, l.length = 2*B.J ∧ RowIn Next l ∧
    (Uses B.right A [e] l ∨ Uses B.left A [e] l)

end HaefligerThurston.Hopf.Rewrite
