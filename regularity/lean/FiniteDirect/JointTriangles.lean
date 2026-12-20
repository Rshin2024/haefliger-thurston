import FiniteDirect.TransportHomology
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Basic
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Category.ModuleCat.EpiMono

/-! # First integral homology from vanishing of additive triangle observables -/

noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteTransport
open CategoryTheory CategoryTheory.Limits Simplicial

variable {n : ℕ}

def TriangleLaw {M : Type*} [AddCommGroup M] (f : Simplex n 1 → M) : Prop :=
  ∀ z : Simplex n 2, f (take (0:Fin 3).succAbove z) -
    f (take (1:Fin 3).succAbove z) + f (take (2:Fin 3).succAbove z) = 0

private theorem source_face (i : Fin 3) (p : Simplex n 2) :
    (simplicial n).δ i p = take i.succAbove p := rfl

theorem triangle_epi (hzero : ∀ {M : Type} [AddCommGroup M] (f : Simplex n 1 → M),
    TriangleLaw f → ∀ x, f x = 0) :
    Epi (((simplicial n).chainComplex (ModuleCat.of ℤ ℤ)).d 2 1) := by
  constructor
  intro Z u v h
  let w := fun p : Simplex n 1 => (simplicial n).ιChainComplex (R:=(ModuleCat.of ℤ ℤ)) p ≫ (u-v)
  have hw : TriangleLaw w := by
    intro p
    have z : (simplicial n).ιChainComplex (R:=(ModuleCat.of ℤ ℤ)) p ≫
        ((simplicial n).chainComplex (ModuleCat.of ℤ ℤ)).d 2 1 ≫ (u-v) = 0 := by
      rw [Preadditive.comp_sub,h,sub_self,Limits.comp_zero]
    rw [← Category.assoc,(simplicial n).ιChainComplex_d (ModuleCat.of ℤ ℤ) (n:=1) p,
      Fin.sum_univ_three] at z
    simp only [Preadditive.add_comp, Preadditive.zsmul_comp, source_face] at z
    norm_num at z
    simp only [w,Preadditive.comp_sub,Fin.succAbove_zero]
    simpa only [sub_eq_add_neg,neg_add_rev,neg_neg] using z
  apply SSet.chainComplex_hom_ext
  intro p
  have e := hzero w hw p
  unfold w at e
  rw [Preadditive.comp_sub] at e
  exact sub_eq_zero.mp e

theorem H1_of_triangle (hzero : ∀ {M : Type} [AddCommGroup M] (f : Simplex n 1 → M),
    TriangleLaw f → ∀ x, f x = 0) :
    IsZero ((simplicial n).homology (ModuleCat.of ℤ ℤ) 1) := by
  apply HomologicalComplex.ExactAt.isZero_homology
  rw [HomologicalComplex.exactAt_iff' _ 2 1 0 (ComplexShape.prev_eq' _ rfl)
    (ComplexShape.next_eq' _ rfl),ShortComplex.moduleCat_exact_iff]
  intro x _
  exact (ModuleCat.epi_iff_surjective _).mp (triangle_epi hzero) x

end FiniteTransport
