import FiniteCritical.HurFaces
import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# A cone on singular simplices kills positive-degree homology

Only the two levels adjacent to the degree of interest enter the chain
identity. The cone choices are functions on sets of simplex labels.
There is no continuity condition on the choices and no condition
involving degeneracies.
-/
noncomputable section
namespace FiniteOrderTools.Hur
open CategoryTheory CategoryTheory.Limits Simplicial

namespace ConeChains

abbrev integral := ModuleCat.of ℤ ℤ

variable {X : SSet.{0}} {k : ℕ}

/-- Extend a choice on simplex labels by the coproduct universal property. -/
def extend (U : X _⦋k⦌ → X _⦋k+1⦌) :
    (X.chainComplex integral).X k ⟶ (X.chainComplex integral).X (k+1) :=
  Sigma.desc fun x => X.ιChainComplex (U x)

lemma extend_simplex (U : X _⦋k⦌ → X _⦋k+1⦌) (x : X _⦋k⦌) :
    X.ιChainComplex x ≫ extend U = X.ιChainComplex (U x) :=
  Sigma.ι_desc _ _

/-- Face zero gives the original simplex. Each remaining cone face
has the opposite sign to the corresponding face coned after deletion. -/
lemma identity (U : X _⦋k+1⦌ → X _⦋k+2⦌) (V : X _⦋k⦌ → X _⦋k+1⦌)
    (h₀ : ∀ x, X.δ 0 (U x) = x)
    (hs : ∀ i : Fin (k+2), ∀ x, X.δ i.succ (U x) = V (X.δ i x)) :
    extend U ≫ (X.chainComplex integral).d (k+2) (k+1) +
      (X.chainComplex integral).d (k+1) k ≫ extend V = 𝟙 _ := by
  apply SSet.chainComplex_hom_ext
  intro x
  rw [Preadditive.comp_add, Category.comp_id, ← Category.assoc,
    extend_simplex, X.ιChainComplex_d, ← Category.assoc,
    X.ιChainComplex_d, Fin.sum_univ_succ]
  simp only [Preadditive.sum_comp, Preadditive.zsmul_comp, extend_simplex,
    Fin.val_zero, Fin.val_succ, pow_zero, one_zsmul, pow_succ, mul_neg_one,
    neg_zsmul, h₀, hs, Finset.sum_neg_distrib, ← sub_eq_add_neg, sub_add_cancel]

lemma vanish (U : X _⦋k+1⦌ → X _⦋k+2⦌) (V : X _⦋k⦌ → X _⦋k+1⦌)
    (h₀ : ∀ x, X.δ 0 (U x) = x)
    (hs : ∀ i : Fin (k+2), ∀ x, X.δ i.succ (U x) = V (X.δ i x)) :
    IsZero (X.homology integral (k+1)) := by
  let C := X.chainComplex integral
  apply HomologicalComplex.ExactAt.isZero_homology
  rw [HomologicalComplex.exactAt_iff' _ (k+2) (k+1) k
    (ComplexShape.prev_eq' _ rfl) (ComplexShape.next_eq' _ rfl), ShortComplex.moduleCat_exact_iff]
  intro z hz
  change C.d (k+1) k z = 0 at hz
  change ∃ y, C.d (k+2) (k+1) y = z
  refine ⟨extend U z, ?_⟩
  have e := ConcreteCategory.congr_hom (identity U V h₀ hs) z
  change C.d (k+2) (k+1) (extend U z) + extend V (C.d (k+1) k z) = z at e
  rwa [hz, map_zero, add_zero] at e

end ConeChains

/-- A compatible choice of singular cones in two adjacent dimensions
fills every integral cycle in degree k + 1. -/
lemma cone_vanish {k : ℕ} {Y : Type} [TopologicalSpace Y]
    (U : C(S (k+1), Y) → C(S (k+2), Y)) (V : C(S k, Y) → C(S (k+1), Y))
    (h₀ : ∀ f, face 0 (U f) = f)
    (hs : ∀ i : Fin (k+2), ∀ f, face i.succ (U f) = V (face i f)) :
    IsZero ((TopCat.toSSet.obj (TopCat.of Y)).homology (ModuleCat.of ℤ ℤ) (k+1)) := by
  let X := TopCat.toSSet.obj (TopCat.of Y)
  let read (j : ℕ) : X _⦋j⦌ ≃ C(S j, Y) := (TopCat.of Y).toSSetObjEquiv _
  let u : X _⦋k+1⦌ → X _⦋k+2⦌ := fun x => (read _).symm (U (read _ x))
  let v : X _⦋k⦌ → X _⦋k+1⦌ := fun x => (read _).symm (V (read _ x))
  refine ConeChains.vanish u v ?_ ?_
  · intro x
    apply (read _).injective
    exact h₀ (read _ x)
  · intro i x
    apply (read _).injective
    exact hs i (read _ x)

end FiniteOrderTools.Hur
