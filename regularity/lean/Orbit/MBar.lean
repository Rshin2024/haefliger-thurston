import Orbit.Base
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Data.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Data.Finsupp.SMul

/-! # Integral bar chains and the alternating torus in every degree -/
noncomputable section
namespace HTOrbit.M
open Equiv

variable {G : Type} {p : ℕ}

abbrev Bar (G : Type) (p : ℕ) := (Fin p → G) →₀ ℤ

/-- Inhomogeneous bar face. The two end faces drop a factor and the inner
faces multiply two successive factors in the order they occur. -/
def face [Mul G] (j : Fin (p+2)) (a : Fin (p+1) → G) (i : Fin p) : G :=
  if j.val ≤ i.val then a i.succ else
    if j.val = i.val+1 then a i.castSucc * a i.succ else a i.castSucc

def bd [Mul G] (a : Fin (p+1) → G) : Bar G p :=
  ∑ j : Fin (p+2), (-1:ℤ)^j.val • Finsupp.single (face j a) 1

def torus (a : Fin p → G) : Bar G p :=
  ∑ σ : Perm (Fin p), (Perm.sign σ : ℤ) • Finsupp.single (a ∘ σ) 1

end HTOrbit.M
