import FiniteCritical.ComponentPerfect
import FiniteCritical.ComponentTriangles
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Basic
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Category.ModuleCat.EpiMono

/-!
# First integral homology of the compact-support simplicial fiber

Every additive observable annihilating triangle boundaries factors
through the relative-endpoint multiplication law on based paths.
The lifted commutator calculation then forces the two-boundary map
to be an epimorphism in Mathlib's integral simplicial chain complex.
-/

noncomputable section
namespace Critical.Component

open CategoryTheory CategoryTheory.Limits Simplicial
open scoped commutatorElement

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {r : ℕ}
    {M : Type*} [AddCommGroup M] {f : Plot E r 1 → M}

theorem TriangleLaw.one (h : TriangleLaw f) : f (edge (1 : Paths E r)) = 0 := by
  have e := h.mul 1 1
  rw [one_mul] at e
  exact add_left_cancel (e.symm.trans (add_zero _).symm)

theorem TriangleLaw.inv (h : TriangleLaw f) (p : Paths E r) :
    f (edge p⁻¹) = - f (edge p) := by
  have e := h.mul p⁻¹ p
  rw [inv_mul_cancel,h.one] at e
  exact eq_neg_of_add_eq_zero_left e.symm

theorem TriangleLaw.eval (h : TriangleLaw f) (ps : List (Paths E r × Paths E r)) :
    f (edge (Word.eval ps)) = 0 := by
  induction ps with
  | nil => exact h.one
  | cons p ps ih =>
    rw [Word.eval_cons,h.mul,ih,commutatorElement_def,h.mul,h.mul,h.mul,h.inv,h.inv]
    abel

variable [Nontrivial E]

theorem TriangleLaw.zero (h : TriangleLaw f) (hr : 1 ≤ r) (gen : FixedLocal E r)
    (x : Plot E r 1) : f x = 0 := by
  obtain ⟨p,rfl⟩ := edge_surjective x
  obtain ⟨ps,hp⟩ := lift_all hr gen p
  rw [h.relative hp,h.eval]

abbrev integral := ModuleCat.of ℤ ℤ

theorem epi_two (hr : 1 ≤ r) (gen : FixedLocal E r) :
    Epi (((source E r).chainComplex integral).d 2 1) := by
  constructor
  intro Z u v h
  let w := fun p : Plot E r 1 => (source E r).ιChainComplex (R:=integral) p ≫ (u-v)
  have hw : TriangleLaw w := by
    intro p
    have z : (source E r).ιChainComplex (R:=integral) p ≫
        ((source E r).chainComplex integral).d 2 1 ≫ (u-v) = 0 := by
      rw [Preadditive.comp_sub,h,sub_self,Limits.comp_zero]
    rw [← Category.assoc,(source E r).ιChainComplex_d integral (n:=1) p,
      Fin.sum_univ_three] at z
    simp only [Preadditive.add_comp, Preadditive.zsmul_comp, source_face] at z
    norm_num at z
    simp only [w,Preadditive.comp_sub]
    simpa only [sub_eq_add_neg,neg_add_rev,neg_neg] using z
  apply SSet.chainComplex_hom_ext
  intro p
  have e := hw.zero hr gen p
  unfold w at e
  rw [Preadditive.comp_sub] at e
  exact sub_eq_zero.mp e

theorem source_H1 (hr : 1 ≤ r) (gen : FixedLocal E r) :
    IsZero ((source E r).homology integral 1) := by
  apply HomologicalComplex.ExactAt.isZero_homology
  rw [HomologicalComplex.exactAt_iff' _ 2 1 0 (ComplexShape.prev_eq' _ rfl)
    (ComplexShape.next_eq' _ rfl),ShortComplex.moduleCat_exact_iff]
  intro x _
  exact (ModuleCat.epi_iff_surjective _).mp (epi_two hr gen) x

end Critical.Component
