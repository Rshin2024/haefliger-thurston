import KoszulReduction
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Tactic.Ring
/-!
# Normal ordering on the first Weyl copy

In the basis of derivative symbols, the translated coordinate x_i - s_i
acts by the negative partial derivative. The construction uses actual
polynomials with coefficients in a commutative ring.
-/
noncomputable section
open scoped IsMulCommutative
namespace HaefligerThurston.Koszul
open MvPolynomial
variable {R I : Type} [CommRing R] [DecidableEq I]

lemma pcomm (i j : I) (f : MvPolynomial I R) :
    pderiv i (pderiv j f) = pderiv j (pderiv i f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add f g h k => simp only [map_add, h, k]
  | mul_X f l h =>
    have hz (a b : I) : pderiv a (pderiv b (X l : MvPolynomial I R)) = 0 := by
      by_cases he : l=b
      · subst b; simp
      · rw [pderiv_X_of_ne he, map_zero]
    simp only [pderiv_mul,map_add,hz,h]
    ring

def partials (R : Type) [CommRing R] (i : I) : Module.End R (MvPolynomial I R) :=
  -(pderiv i).toLinearMap

def imageSet (I R : Type) [CommRing R] := Set.range (partials (I:=I) R)

lemma comm : ∀ a ∈ imageSet I R, ∀ b ∈ imageSet I R, a*b=b*a := by
  rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
  apply LinearMap.ext
  intro f
  change -pderiv i (-pderiv j f) = -pderiv j (-pderiv i f)
  rw [map_neg,map_neg,pcomm]

omit [DecidableEq I] in
lemma build {A : Type} [Ring A] [Algebra R A] (f : I → A)
    (h : ∀ a ∈ Set.range f, ∀ b ∈ Set.range f, a*b=b*a) :
    ∃ F : MvPolynomial I R →ₐ[R] A, ∀ i, F (X i) = f i := by
  let B := Algebra.adjoin R (Set.range f)
  have := Algebra.isMulCommutative_adjoin R h
  let g : I → B := fun i => ⟨f i,Algebra.subset_adjoin ⟨i,rfl⟩⟩
  let F : MvPolynomial I R →ₐ[R] A := B.val.comp (MvPolynomial.aeval g)
  refine ⟨F,fun i => ?_⟩
  rw [show F = B.val.comp (MvPolynomial.aeval g) from rfl,AlgHom.comp_apply,aeval_X];rfl

def op : MvPolynomial I R →ₐ[R] Module.End R (MvPolynomial I R) :=
  (build (R:=R) (A:=Module.End R (MvPolynomial I R)) (partials R) comm).choose

lemma op_X (i : I) (p : MvPolynomial I R) : op (X i) p = -pderiv i p := by
  have h : op (X i : MvPolynomial I R) = partials R i :=
    (build (R:=R) (A:=Module.End R (MvPolynomial I R)) (partials R) comm).choose_spec i
  rw [h];rfl

lemma op_const (r : R) (p : MvPolynomial I R) : op (C r) p = r • p := by
  change op (algebraMap R _ r) p = _
  rw [AlgHom.commutes,Module.algebraMap_end_apply]

end HaefligerThurston.Koszul
