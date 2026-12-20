import Pair.GIndex
import Pair.GMany
import Pair.GTransportRank
import Peak.GTransportResult
import Gap.Answer
import Endpoint.EComparison

/-! # The first positive transport homology in both models

For n below twice the order minus two, the two-color obstruction gives
degree two. In the complementary range use the general bar obstruction.
Degree one always vanishes by perfectness and the geometric comparison.
-/
noncomputable section
namespace HTPair.G
open Cardinal Critical.Component CategoryTheory.Limits

private def PairRanks (n d k : ℕ) : Prop :=
    Module.rank ℤ ↥((source (FiniteTransport.E n) (d+1)).homology (ModuleCat.of ℤ ℤ) k) = 2 ^ ℵ₀ ∧
    Module.rank ℤ ↥((@FiniteTransport.simplicial ⟨d⟩ n).homology
      (ModuleCat.of ℤ ℤ) k) = 2 ^ ℵ₀ ∧
    Module.rank ℚ ↥((source (FiniteTransport.E n) (d+1)).homology (ModuleCat.of ℚ ℚ) k) = 2 ^ ℵ₀ ∧
    Module.rank ℚ ↥((@FiniteTransport.simplicial ⟨d⟩ n).homology
      (ModuleCat.of ℚ ℚ) k) = 2 ^ ℵ₀

private theorem from_shape (h : Obstruction) (q : Shape) : PairRanks q.n q.d q.p := by
  have hp := plots_many (h q)
  have hj := joint_many (h q)
  exact ⟨plots_rank hp,joint_rank hj,plots_rank_Q hp,joint_rank_Q hj⟩

private theorem at_degree_two (h : Obstruction) (n d : ℕ)
    (hd : 0 < d) (hn : 1 ≤ n) (lo : n < 2*d) : PairRanks n d 2 :=
  from_shape h ⟨n,d,hd,lo,hn⟩

/-- Both compact transport models have continuum rank in degree two in
the two-color range, over the integers and over the rationals. -/
theorem transport_ranks_of (h : Obstruction) (n r : ℕ)
    (hr : 2 ≤ r) (hn : 1 ≤ n) (lo : n < 2*(r-1)) :
    Module.rank ℤ ↥((source (FiniteTransport.E n) r).homology (ModuleCat.of ℤ ℤ) 2) = 2 ^ ℵ₀ ∧
    Module.rank ℤ ↥((@FiniteTransport.simplicial ⟨r-1⟩ n).homology
      (ModuleCat.of ℤ ℤ) 2) = 2 ^ ℵ₀ ∧
    Module.rank ℚ ↥((source (FiniteTransport.E n) r).homology (ModuleCat.of ℚ ℚ) 2) = 2 ^ ℵ₀ ∧
    Module.rank ℚ ↥((@FiniteTransport.simplicial ⟨r-1⟩ n).homology
      (ModuleCat.of ℚ ℚ) 2) = 2 ^ ℵ₀ := by
  cases r with
  | zero => omega
  | succ d => exact at_degree_two h n d (by omega) hn lo

/-- The continuum lower and upper bounds coincide at the first positive
degree for every positive dimension and every integer regularity at least two. -/
theorem transport_first_of (h : Obstruction) (n r : ℕ) (hr : 2 ≤ r) (hn : 1 ≤ n) :
    Module.rank ℤ ↥((source (FiniteTransport.E n) r).homology
      (ModuleCat.of ℤ ℤ) (firstPlotDegree n r)) = 2 ^ ℵ₀ ∧
    Module.rank ℤ ↥((@FiniteTransport.simplicial ⟨r-1⟩ n).homology
      (ModuleCat.of ℤ ℤ) (firstPlotDegree n r)) = 2 ^ ℵ₀ ∧
    Module.rank ℚ ↥((source (FiniteTransport.E n) r).homology
      (ModuleCat.of ℚ ℚ) (firstPlotDegree n r)) = 2 ^ ℵ₀ ∧
    Module.rank ℚ ↥((@FiniteTransport.simplicial ⟨r-1⟩ n).homology
      (ModuleCat.of ℚ ℚ) (firstPlotDegree n r)) = 2 ^ ℵ₀ := by
  rcases le_or_gt (2*(r-1)) n with high | low
  · exact Peak.G.transport_ranks n r (firstPlotDegree n r) hr high
      ((firstPlotDegree_le n r _ hr (by omega)).mp le_rfl).2
  rw [firstPlotDegree_low n r hr hn low]
  exact transport_ranks_of h n r hr hn low

/-- All strictly lower positive integral homology groups vanish.
This part is independent of the two-color obstruction. -/
theorem transport_below (n r : ℕ) (hr : 2 ≤ r) (hn : 1 ≤ n)
    (j : ℕ) (hj : 0 < j) (below : j < firstPlotDegree n r) :
    IsZero ((source (FiniteTransport.E n) r).homology (ModuleCat.of ℤ ℤ) j) ∧
    IsZero ((@FiniteTransport.simplicial ⟨r-1⟩ n).homology (ModuleCat.of ℤ ℤ) j) := by
  rcases le_or_gt (2*(r-1)) n with high | low
  · rw [firstPlotDegree_high n r hr high] at below
    have hs : j*(r-1) < n :=
      (Nat.mul_le_mul_right (r-1) (Nat.le_of_lt_succ below)).trans_lt
        (HTRange.strict_div (r := r) (by omega))
    exact ⟨HTRange.continuous_homology n r j hr hj hs,HTRange.joint_homology n r j hr hj hs⟩
  rw [firstPlotDegree_low n r hr hn low] at below
  obtain rfl : j = 1 := by omega
  have hn' : 0 < n := by omega
  have hr' : 1 ≤ r := by omega
  refine ⟨FinitePerfect.H_one n r hn' hr',?_⟩
  let _ : FiniteDirect.Regularity := ⟨r-1⟩
  let x := PlainFiniteHaefliger.basepoint n
  have ac := (HTEndpoint.through_iff_joint n 1 hn' x).mp
    (FinitePerfect.connectivity n r hn' hr' x)
  exact ((FiniteTransport.Box.transports n).acyclic_iff 1).mp ac 1 (by decide) le_rfl

end HTPair.G
