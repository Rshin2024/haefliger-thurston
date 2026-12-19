import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Tactic.Module
import Mathlib.Tactic.Abel

/-! Exterior contractions and ordinary polynomial derivatives in the
translation directions. The base ring is arbitrary and commutative. -/
noncomputable section
namespace HaefligerThurston.Koszul
open MvPolynomial TensorProduct ExteriorAlgebra
variable {R L I : Type} [CommRing R] [AddCommGroup L] [Module R L]
    [DecidableEq I]

structure Coordinates (R L I : Type) [CommRing R] [AddCommGroup L] [Module R L]
    [DecidableEq I] where
  e : I → L
  u : I → Module.Dual R L
  dual : ∀ i j, u i (e j) = if i=j then 1 else 0

abbrev E (R L : Type) [CommRing R] [AddCommGroup L] [Module R L] := ExteriorAlgebra R L
abbrev Terms (R L I : Type) [CommRing R] [AddCommGroup L] [Module R L] :=
  E R L ⊗[R] MvPolynomial I R

namespace Coordinates
variable (C : Coordinates R L I)

def low (i : I) : E R L →ₗ[R] E R L :=
  CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R L)) (C.u i)
def up (i : I) : E R L →ₗ[R] E R L :=
  LinearMap.mulLeft R (ι R (C.e i))
def delta (i : I) : Module.End R (Terms R L I) :=
  TensorProduct.map (C.low i) (LinearMap.mulLeft R (X i))
def insert (i : I) : Module.End R (Terms R L I) :=
  TensorProduct.map (C.up i) (pderiv i).toLinearMap

lemma low_cons (i : I) (x : L) (v : E R L) :
    C.low i (ι R x * v) = C.u i x • v - ι R x * C.low i v :=
  CliffordAlgebra.contractLeft_ι_mul _ _ _

lemma low_up (i j : I) (v : E R L) :
    C.low i (C.up j v) = (if i=j then v else 0) - C.up j (C.low i v) := by
  simp only [up,LinearMap.mulLeft_apply,low_cons,C.dual,ite_smul,one_smul,zero_smul]

lemma double (i j : I) (v : E R L) (p : MvPolynomial I R) :
    C.delta i (C.insert j (v ⊗ₜ[R] p)) + C.insert j (C.delta i (v ⊗ₜ[R] p)) =
    if i=j then v ⊗ₜ[R] (X i * pderiv i p) + C.up i (C.low i v) ⊗ₜ[R] p else 0 := by
  have ev (z : MvPolynomial I R) : (pderiv j).toLinearMap z = pderiv j z := rfl
  simp only [delta,insert,map_tmul,LinearMap.mulLeft_apply,ev,
    low_up,pderiv_mul,sub_tmul,tmul_add]
  by_cases h : i=j
  · subst j
    simp only [ite_true,pderiv_X,Pi.single_eq_same,one_mul]
    abel
  · simp [h,pderiv_X_of_ne h]

end Coordinates
end HaefligerThurston.Koszul
