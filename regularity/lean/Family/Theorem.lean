import Family.GRank
import Family.GSpheres
import Family.MAnswer
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# A counterexample for each finite integer differentiability order at least two

At order r use the space of framed germs in codimension 2(r-1). Its first
nontrivial homotopy group is in degree 2r. For the space definitions see
FiniteDirect.Order and FiniteDirect.PlainQuestion. The parameter of Framed
is the predecessor of the differentiability order.
-/
noncomputable section
namespace FiniteOrders
open Cardinal
open scoped Topology TensorProduct nonZeroDivisors

theorem every_order (r : ℕ) (hr : 2 ≤ r)
    (x : @PlainFiniteHaefliger.Framed ⟨r-1⟩ (2*(r-1))) :
    (∀ i : ℕ, i < 2*r →
       Subsingleton (π_ i (@PlainFiniteHaefliger.Framed ⟨r-1⟩ (2*(r-1))) x)) ∧
    Nontrivial (π_ (2*r) (@PlainFiniteHaefliger.Framed ⟨r-1⟩ (2*(r-1))) x) ∧
    #(π_ (2*r) (@PlainFiniteHaefliger.Framed ⟨r-1⟩ (2*(r-1))) x) = 2 ^ ℵ₀ := by
  let _ : NeZero (r-1) := ⟨by omega⟩
  rw [show 2*r = 2*(r-1) + 2 by omega]
  exact ⟨fun i hi => HTFamily.through_succ (r-1) x i (by omega),
         HTFamily.first_failure (r-1) x, HTFamily.first_cardinal (r-1) x⟩

theorem failing_degree (r : ℕ) (hr : 2 ≤ r) :
    2*r ≤ 2*(2*(r-1)) := by omega

theorem sphere (d : ℕ) (hd : 0 < d) :
    ∃ f : C(↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (2*d+3))) 1),
        @PlainFiniteHaefliger.Framed ⟨d⟩ (2*d)),
      ¬ ∃ g : C(↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin (2*d+3))) 1),
        @PlainFiniteHaefliger.Framed ⟨d⟩ (2*d)),
          ∀ z : ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (2*d+3))) 1),
            g ⟨z.val, Metric.sphere_subset_closedBall z.property⟩ = f z := by
  let _ : NeZero d := ⟨Nat.ne_of_gt hd⟩
  exact HTFamily.sphere_nonextension d

theorem integral_rank (d : ℕ) (hd : 0 < d)
    (x : @PlainFiniteHaefliger.Framed ⟨d⟩ (2*d)) :
    Module.rank ℤ (Additive (π_ (2*d+2) (@PlainFiniteHaefliger.Framed ⟨d⟩ (2*d)) x))
      = 2 ^ ℵ₀ := by
  let _ : NeZero d := ⟨Nat.ne_of_gt hd⟩
  exact HTFamily.first_rank d x

theorem rational_rank (d : ℕ) (hd : 0 < d)
    (x : @PlainFiniteHaefliger.Framed ⟨d⟩ (2*d)) :
    Module.rank ℚ (ℚ ⊗[ℤ] Additive (π_ (2*d+2) (@PlainFiniteHaefliger.Framed ⟨d⟩ (2*d)) x))
      = 2 ^ ℵ₀ := by
  let A := Additive (π_ (2*d+2) (@PlainFiniteHaefliger.Framed ⟨d⟩ (2*d)) x)
  have step := IsLocalizedModule.rank_eq ℤ⁰ le_rfl (TensorProduct.mk ℤ ℚ A 1)
  have bridge := IsLocalization.rank_eq ℚ ℤ⁰ (N := ℚ ⊗[ℤ] A) le_rfl
  refine bridge.trans (Eq.trans ?_ (integral_rank d hd x))
  convert step using 2
  exact Subsingleton.elim _ _

theorem independent (d : ℕ) (hd : 0 < d)
    (x : @PlainFiniteHaefliger.Framed ⟨d⟩ (2*d)) :
    ∃ L : ((ℕ → Bool) →₀ ℤ) →ₗ[ℤ]
      Additive (π_ (2*d+2) (@PlainFiniteHaefliger.Framed ⟨d⟩ (2*d)) x),
      Function.Injective L := by
  let _ : NeZero d := ⟨Nat.ne_of_gt hd⟩
  exact HTFamily.first_free d x

theorem homology_rank (d : ℕ) (hd : 0 < d) :
    Module.rank ℤ ↥((TopCat.toSSet.obj (TopCat.of
      (@PlainFiniteHaefliger.Framed ⟨d⟩ (2*d)))).homology
      (ModuleCat.of ℤ ℤ) (2*d+2)) = 2 ^ ℵ₀ := by
  let _ : NeZero d := ⟨Nat.ne_of_gt hd⟩
  exact HTFamily.first_homology_rank d

theorem many_spheres (d : ℕ) (hd : 0 < d) :
    ∃ F : (ℕ → Bool) → C(↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (2*d+3))) 1),
         @PlainFiniteHaefliger.Framed ⟨d⟩ (2*d)),
      (∀ b c, b ≠ c → ¬(F b).Homotopic (F c)) ∧
      ∀ b, ¬ ∃ g : C(↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin (2*d+3))) 1),
         @PlainFiniteHaefliger.Framed ⟨d⟩ (2*d)),
        ∀ z : ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (2*d+3))) 1),
          g ⟨z.val, Metric.sphere_subset_closedBall z.property⟩ = F b z := by
  let _ : NeZero d := ⟨Nat.ne_of_gt hd⟩
  exact HTFamily.G.many_spheres d

theorem refutation :
    ¬ (∀ r : FiniteDirect.Regularity, ∀ n : ℕ, 0 < n →
        ∀ x : @PlainFiniteHaefliger.Framed r n, ∀ i : ℕ, i ≤ 2*n →
          Subsingleton (π_ i (@PlainFiniteHaefliger.Framed r n) x)) := by
  intro h
  exact not_subsingleton_iff_nontrivial.mpr
    (HTFamily.first_failure 1 (HTFamily.G.origin 1))
    (h ⟨1⟩ 2 (by decide) (HTFamily.G.origin 1) 4 le_rfl)

#check every_order
#check sphere
#check refutation
#print axioms every_order
#print axioms failing_degree
#print axioms sphere
#print axioms refutation
#print axioms integral_rank
#print axioms rational_rank
#print axioms independent
#print axioms homology_rank
#print axioms many_spheres
#print axioms FamilyTorus.answer
#print axioms HTFamily.generator
#print axioms HTFamily.M.independent_tori
#print axioms HTFamily.joint_rank_Q
#print axioms HTFamily.plots_rank_Q
end FiniteOrders
