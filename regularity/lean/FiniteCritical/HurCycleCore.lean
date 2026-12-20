import FiniteCritical.HurBasic
import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# A cocycle test on the integral simplicial chain complex

Evaluate a cocycle on a difference of simplices with identical faces.
The argument uses the categorical coproduct itself and works with
coefficients in any abelian group.
-/

noncomputable section
namespace FiniteOrderTools.Hur.Cycle
open CategoryTheory CategoryTheory.Limits Simplicial

abbrev integral := ModuleCat.of ℤ ℤ

variable {A : Type} [AddCommGroup A]

def send : A →+ (integral ⟶ ModuleCat.of ℤ A) where
  toFun a := ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ A a)
  map_zero' := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro k
    change ℤ at k
    change k • (0:A) = 0
    exact smul_zero _
  map_add' a b := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro k
    change ℤ at k
    change k • (a+b) = k • a + k • b
    exact smul_add _ _ _

lemma send_value (a : A) : (send a).hom (1:ℤ) = a := one_smul ℤ a

variable {X : SSet.{0}} {k : ℕ}

def evaluate (w : X _⦋k⦌ → A) : (X.chainComplex integral).X k ⟶ ModuleCat.of ℤ A :=
  Sigma.desc (fun x => send (w x))

lemma on_simplex (w : X _⦋k⦌ → A) (x : X _⦋k⦌) :
    X.ιChainComplex x ≫ evaluate w = send (w x) :=
  Sigma.ι_desc _ _

lemma on_boundaries (w : X _⦋k⦌ → A)
    (h : ∀ x : X _⦋k+1⦌, ∑ i : Fin (k+2), (-1:ℤ)^i.val • w (X.δ i x) = 0) :
    (X.chainComplex integral).d (k+1) k ≫ evaluate w = 0 := by
  apply SSet.chainComplex_hom_ext
  intro x
  rw [← Category.assoc,X.ιChainComplex_d]
  simp only [Preadditive.sum_comp,Preadditive.zsmul_comp,on_simplex,Limits.comp_zero]
  simpa only [map_sum,map_zsmul,map_zero] using congrArg send (h x)

lemma same_faces {x y : X _⦋k+1⦌} (e : ∀ i : Fin (k+2), X.δ i x = X.δ i y) :
    (X.ιChainComplex x - X.ιChainComplex y) ≫ (X.chainComplex integral).d (k+1) k = 0 := by
  rw [Preadditive.sub_comp,X.ιChainComplex_d,X.ιChainComplex_d]
  simp only [e,sub_self]

theorem equal_values (w : X _⦋k+1⦌ → A)
    (he : ∀ z : X _⦋k+2⦌, ∑ i : Fin (k+3), (-1:ℤ)^i.val • w (X.δ i z) = 0)
    (h : IsZero (X.homology integral (k+1)))
    {x y : X _⦋k+1⦌} (e : ∀ i : Fin (k+2), X.δ i x = X.δ i y) :
    w x = w y := by
  let C := X.chainComplex integral
  change IsZero (C.homology (k+1)) at h
  rw [← HomologicalComplex.exactAt_iff_isZero_homology,
    HomologicalComplex.exactAt_iff' _ (k+2) (k+1) k
      (ComplexShape.prev_eq' _ rfl) (ComplexShape.next_eq' _ rfl)] at h
  have a : (X.ιChainComplex x - X.ιChainComplex y) ≫ evaluate w = 0 :=
    h.comp_eq_zero (same_faces e) (on_boundaries w he)
  rw [Preadditive.sub_comp,on_simplex,on_simplex] at a
  have b : send (w x) = send (w y) := sub_eq_zero.mp a
  exact (send_value _).symm.trans
    ((congrArg (fun q : integral ⟶ ModuleCat.of ℤ A => q.hom (1:ℤ)) b).trans (send_value _))

end FiniteOrderTools.Hur.Cycle
