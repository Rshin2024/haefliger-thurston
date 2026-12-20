import Bare.Question
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.SetTheory.Cardinal.Arithmetic

/- Question only. The proof does not import any challenge declaration. -/
noncomputable section
namespace StandardGerms
open Cardinal
open scoped Topology TensorProduct

axiom unique (n : ℕ) (r : ℕ∞) (hr : 1 ≤ r) :
    ∃! D : C(BGerms r n,BGL n), Derivative D

axiom inhabited (n : ℕ) (r : ℕ∞) (hr : 1 ≤ r)
    (D : C(BGerms r n,BGL n)) (h : Derivative D) :
    Nonempty (Fiber D)

axiom criterion (n : ℕ) (r : ℕ∞) (hr : 1 ≤ r)
    (D : C(BGerms r n,BGL n)) (h : Derivative D) :
    (∀ x : Fiber D, ∀ i : ℕ, i ≤ 2*n → Subsingleton (π_ i (Fiber D) x)) ↔
      n ≤ 1 ∨ r = 1 ∨ r = ⊤

axiom plane (D : C(BGerms 2 2,BGL 2)) (h : Derivative D) (x : Fiber D) :
    (∀ i : ℕ, i ≤ 3 → Subsingleton (π_ i (Fiber D) x)) ∧
    Nontrivial (π_ 4 (Fiber D) x) ∧ #(π_ 4 (Fiber D) x) = 2 ^ ℵ₀ ∧
    Module.rank ℚ (ℚ ⊗[ℤ] Additive (π_ 4 (Fiber D) x)) = 2 ^ ℵ₀

axiom counterexample :
    ∃ D : C(BGerms 2 2,BGL 2), Derivative D ∧
      ∃ f : C(↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1), Fiber D),
        ¬ ∃ g : C(↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin 5)) 1), Fiber D),
          ∀ z : ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1),
            g ⟨z.val,Metric.sphere_subset_closedBall z.property⟩ = f z

axiom refutation : ¬ Conjecture

axiom exact_first (n r : ℕ) (hn : 1 ≤ n) (hr : 2 ≤ r)
    (D : C(BGerms r n,BGL n)) (h : Derivative D) (x : Fiber D) :
    (∀ i : ℕ, i < n + max 2 ((n-1)/(r-1)+1) → Subsingleton (π_ i (Fiber D) x)) ∧
      Nontrivial (π_ (n + max 2 ((n-1)/(r-1)+1)) (Fiber D) x) ∧
      #(π_ (n + max 2 ((n-1)/(r-1)+1)) (Fiber D) x) = 2 ^ ℵ₀

axiom exact_rank (n r k : ℕ) (hn : 1 ≤ n) (hr : 2 ≤ r)
    (hk : k = n + max 2 ((n-1)/(r-1)+1))
    (D : C(BGerms r n,BGL n)) (h : Derivative D) (x : Fiber D)
    [Nontrivial (Fin k)] :
    Module.rank ℤ (Additive (π_ k (Fiber D) x)) = 2 ^ ℵ₀ ∧
    Module.rank ℚ (ℚ ⊗[ℤ] Additive (π_ k (Fiber D) x)) = 2 ^ ℵ₀

axiom round (n r N : ℕ) (hn : 1 ≤ n) (hr : 2 ≤ r)
    (D : C(BGerms r n,BGL n)) (h : Derivative D) :
    (∀ i : ℕ, i ≤ N →
      ∀ f : C(↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (i+1))) 1), Fiber D),
        ∃ g : C(↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin (i+1))) 1), Fiber D),
          ∀ z : ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (i+1))) 1),
            g ⟨z.val,Metric.sphere_subset_closedBall z.property⟩ = f z) ↔
      N < n + max 2 ((n-1)/(r-1)+1)

end StandardGerms
