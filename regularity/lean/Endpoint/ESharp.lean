import Endpoint.EObstruction
import Range.Theorem

/-!
# The first homology degree beyond the strict range

At a positive finite order at least two, known lower-range vanishing
isolates the next obstruction as a single ordinary integral homology
group of compactly supported plots.
-/
noncomputable section
namespace HTEndpoint
open CategoryTheory.Limits Critical.Component FiniteTransport
open scoped Topology

theorem first_uncovered_iff (n r p : ℕ) (hr : 2 ≤ r) (hp : 0 < p)
    (hl : (p-1)*(r-1) < n) (x : @PlainFiniteHaefliger.Framed ⟨r-1⟩ n) :
    Subsingleton (π_ (n+p) (@PlainFiniteHaefliger.Framed ⟨r-1⟩ n) x) ↔
      IsZero ((source (E n) r).homology (ModuleCat.of ℤ ℤ) p) := by
  have hn := lt_of_le_of_lt (Nat.zero_le _) hl
  refine next_iff n r p hn hr hp ?_ x
  intro j hj he
  exact HTRange.continuous_homology n r j hr hj
    ((Nat.mul_le_mul_right _ (Nat.le_pred_of_lt he)).trans_lt hl)

/-- At order two the test degree is exactly 2n. -/
theorem order_two_iff (n : ℕ) (hn : 0 < n) (x : @PlainFiniteHaefliger.Framed ⟨1⟩ n) :
    Subsingleton (π_ (2*n) (@PlainFiniteHaefliger.Framed ⟨1⟩ n) x) ↔
      IsZero ((source (E n) 2).homology (ModuleCat.of ℤ ℤ) n) := by
  rw [two_mul]
  exact first_uncovered_iff n 2 n le_rfl hn (by simp; omega) x

end HTEndpoint
