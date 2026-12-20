import Family.Theorem

/-! # Finite differentiability orders satisfying Haefliger–Thurston in all codimensions

The upper bound uses only the family of counterexamples. The argument
is separate from the order-one proof. The stored parameter of Framed is
the predecessor of the actual differentiability order.
-/

noncomputable section
namespace FiniteOrders
open scoped Topology

def AllCodim (r : ℕ) : Prop :=
  ∀ n : ℕ, 0 < n →
    ∀ x : @PlainFiniteHaefliger.Framed ⟨r-1⟩ n,
      ∀ i : ℕ, i ≤ 2*n →
        Subsingleton (π_ i (@PlainFiniteHaefliger.Framed ⟨r-1⟩ n) x)

theorem only_one (r : ℕ) (hr : 0 < r) (h : AllCodim r) : r = 1 := by
  by_contra hn
  have hr' : 2 ≤ r := by omega
  let x := @PlainFiniteHaefliger.basepoint ⟨r-1⟩ (2*(r-1))
  have h₀ := h (2*(r-1)) (by omega) x (2*r) (failing_degree r hr')
  exact not_subsingleton_iff_nontrivial.mpr (every_order r hr' x).2.1 h₀

#print axioms only_one
end FiniteOrders
