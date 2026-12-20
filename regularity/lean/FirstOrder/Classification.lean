import FirstOrder.Finish
import FirstOrder.Induction
import FirstOrder.RResult
import FirstOrder.CEvaluate

/-!
# Which finite integer regularities satisfy Haefliger–Thurston in all codimensions?

The universal codimension condition holds exactly at order one.
The order-one result holds in every degree. For higher finite orders
the witness codimension and degree are given by FiniteOrders.every_order.
-/

noncomputable section
namespace HTFirst
open FiniteOrderTools

theorem simultaneous (n : ℕ) (hn : 0 < n) (p : ℕ) (I : Type) [Countable I] :
    Subsingleton ((X n I).complex.H p) :=
  array_induction (@reduction) (@Relation.evaluate) n hn p I

theorem joint_all (n : ℕ) (hn : 0 < n) (N : ℕ) :
    Strip.Acyclic (FiniteTransport.Box.transports n) N :=
  joint_of_singleton n (fun p _ => simultaneous n hn p Unit) N

#print axioms simultaneous
#print axioms joint_all
end HTFirst

namespace FiniteOrders
open scoped Topology

theorem first_order (n : ℕ) (hn : 0 < n)
    (x : @PlainFiniteHaefliger.Framed ⟨0⟩ n) (k : ℕ) :
    Subsingleton (π_ k (@PlainFiniteHaefliger.Framed ⟨0⟩ n) x) :=
  first_of_joint HTFirst.joint_all n hn x k

theorem first_extension (n : ℕ) (hn : 0 < n) (k : ℕ)
    (f : C(↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (k+1))) 1),
              @PlainFiniteHaefliger.Framed ⟨0⟩ n)) :
    ∃ g : C(↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin (k+1))) 1),
              @PlainFiniteHaefliger.Framed ⟨0⟩ n),
      ∀ z : ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (k+1))) 1),
        g ⟨z.val, Metric.sphere_subset_closedBall z.property⟩ = f z :=
  spheres_of_joint HTFirst.joint_all n hn k f

theorem classification (r : ℕ) (hr : 0 < r) :
    (∀ n : ℕ, 0 < n → ∀ x : @PlainFiniteHaefliger.Framed ⟨r-1⟩ n,
       ∀ k : ℕ, k ≤ 2*n →
         Subsingleton (π_ k (@PlainFiniteHaefliger.Framed ⟨r-1⟩ n) x)) ↔ r = 1 :=
  classification_of_joint HTFirst.joint_all r hr

theorem classification_all_degrees (r : ℕ) (hr : 0 < r) :
    (∀ n : ℕ, 0 < n → ∀ x : @PlainFiniteHaefliger.Framed ⟨r-1⟩ n,
       ∀ k : ℕ, Subsingleton (π_ k (@PlainFiniteHaefliger.Framed ⟨r-1⟩ n) x)) ↔ r = 1 :=
  weakly_contractible_iff_of_joint HTFirst.joint_all r hr

theorem classification_spheres (r : ℕ) (hr : 0 < r) :
    (∀ n : ℕ, 0 < n → ∀ k : ℕ, k ≤ 2*n →
      ∀ f : C(↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (k+1))) 1),
               @PlainFiniteHaefliger.Framed ⟨r-1⟩ n),
      ∃ g : C(↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin (k+1))) 1),
               @PlainFiniteHaefliger.Framed ⟨r-1⟩ n),
        ∀ z : ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (k+1))) 1),
          g ⟨z.val, Metric.sphere_subset_closedBall z.property⟩ = f z) ↔ r = 1 :=
  (all_spheres_iff r).trans (classification_of_joint HTFirst.joint_all r hr)

#print axioms first_order
#print axioms first_extension
#print axioms classification
#print axioms classification_all_degrees
#print axioms classification_spheres
#print axioms every_order
#print axioms rational_rank
#print axioms refutation

end FiniteOrders
