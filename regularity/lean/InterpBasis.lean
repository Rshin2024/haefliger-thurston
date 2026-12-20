import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Perm

/-! Auxiliary polynomials for the current-algebra interpolation. -/
noncomputable section

namespace HaefligerThurston.Interpolation
open MvPolynomial
variable {k J P : Type} [Field k]

/-- The anchor is evaluated at 1 and the other slots at the moving variables. -/
def point (k : Type) [Field k] (j : Option J) : MvPolynomial J k :=
  match j with
  | none => 1
  | some i => X i

def gate [Fintype P] (x : P → MvPolynomial J k) : MvPolynomial J k :=
  ∏ p, (x p * (x p - 1))

def cross [Fintype J] [DecidableEq J] {L : ℕ}
    (x : Fin L × J → MvPolynomial P k) : MvPolynomial P k :=
  ∏ p, ∏ q, if p.2 = q.2 then 1 else x p - x q

def delta (k J : Type) [Field k] [Fintype J] [DecidableEq J] (L : ℕ) : MvPolynomial J k :=
  let x := fun p : Fin L × J => (X p.2 : MvPolynomial J k)
  gate x * cross x

def assigned {L : ℕ} (σ : Equiv.Perm J) : Fin L × J → Option J :=
  fun p => some (σ p.2)
end HaefligerThurston.Interpolation
