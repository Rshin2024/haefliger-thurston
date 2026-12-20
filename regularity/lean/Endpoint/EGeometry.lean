import Endpoint.EPlot
import FiniteDirect.EvenDirect

/-!
# Integral plot homology and framed connectivity in finite regularity

The transfer from continuous spatial jets to joint transports applies
for orders at least two. In order one the elementary packing theorem
already gives connectivity through one more than the codimension.
-/
noncomputable section
namespace HTEndpoint

open HTRange Critical.Component FiniteTransport CategoryTheory.Limits
open scoped Topology

/-- Integral plot homology vanishing through p implies framed connectivity
through n+p. No strict relation between p, r and n enters this transfer. -/
theorem through_of_homology (n r p : ℕ) (hn : 0 < n) (hr : 2 ≤ r)
    (h : ∀ k : ℕ, 0 < k → k ≤ p →
      IsZero ((source (E n) r).homology (ModuleCat.of ℤ ℤ) k))
    (x : @PlainFiniteHaefliger.Framed ⟨r-1⟩ n) (i : ℕ) (hi : i ≤ n+p) :
    Subsingleton (π_ i (@PlainFiniteHaefliger.Framed ⟨r-1⟩ n) x) := by
  let _ : FiniteDirect.Regularity := ⟨r-1⟩
  have e : FiniteDirect.order = r :=
    PlainFiniteHaefliger.represented_order r (by omega)
  refine framed_of_fill n p hn (by rwa [e]) ?_ x i hi
  rw [e]
  exact fill_of_homology n r p h

/-- The degree-one implication including the first-order endpoint. -/
theorem one_more_of_H1 (n r : ℕ) (hn : 0 < n) (hr : 1 ≤ r)
    (h : IsZero ((source (E n) r).homology (ModuleCat.of ℤ ℤ) 1)) :
    @PlainFiniteHaefliger.QuestionAt ⟨r-1⟩ n := by
  rcases hr.eq_or_lt with he | h₂
  · exact PlainFiniteHaefliger.through_succ_subcritical n r hr (by omega)
  intro x i hi
  refine through_of_homology n r 1 hn h₂ ?_ x i hi
  intro k hk hk'
  obtain rfl : k = 1 := by omega
  exact h

end HTEndpoint
