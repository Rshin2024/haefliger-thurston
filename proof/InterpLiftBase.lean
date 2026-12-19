import InterpConditions
import InterpScalar

noncomputable section
namespace HaefligerThurston.Interpolation
open MvPolynomial

variable {k J n Γ : Type} [Field k] [Fintype n] [DecidableEq n]

def constantMatrix (J : Type) :=
  (Algebra.ofId k (MvPolynomial J k)).mapMatrix (m:=n)

def lifted (g : Γ → Option J → Matrix n n k) : Γ → Option J → Matrix n n (MvPolynomial J k) :=
  fun x i => constantMatrix J (g x i)

variable [Fintype J]

def current (g : Γ → Option J → Matrix n n k) (x : Γ) (e : ℕ) :
    Matrix n n (MvPolynomial J k) := ∑ j, point k j ^ (e+1) • lifted g x j

end HaefligerThurston.Interpolation
