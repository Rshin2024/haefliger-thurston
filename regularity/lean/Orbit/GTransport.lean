import Orbit.GMany
import Orbit.GTransportRank
import Endpoint.EObstruction
import Mathlib.LinearAlgebra.Dimension.Subsingleton

/-! # Integral and rational transport ranks in degree n -/
noncomputable section
namespace HTOrbit.G
open Cardinal Critical.Component CategoryTheory.Limits

open scoped Topology

def Obstruction : Prop := ∀ d : Shape, M.IndependentFamily d

abbrev Fiber (n r : ℕ) := @PlainFiniteHaefliger.Framed ⟨r-1⟩ n

abbrev setting (n r : ℕ) (hr : 2 ≤ r) (hn : 2 ≤ n) (lo : n < 2*(r-1)) : Shape :=
  ⟨n,r-1,Nat.sub_pos_of_lt hr,lo,hn⟩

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
  exact ⟨plots_rank hp, joint_rank hj, plots_rank_Q hp, joint_rank_Q hj⟩

private theorem at_dimension (h : Obstruction) (n d : ℕ)
    (hd : 0 < d) (hn : 2 ≤ n) (lo : n < 2*d) : PairRanks n d n :=
  from_shape h ⟨n,d,hd,lo,hn⟩

theorem transport_ranks_of (h : Obstruction) (n r : ℕ)
    (hr : 2 ≤ r) (hn : 2 ≤ n) (lo : n < 2*(r-1)) :
    Module.rank ℤ ↥((source (FiniteTransport.E n) r).homology (ModuleCat.of ℤ ℤ) n) = 2 ^ ℵ₀ ∧
    Module.rank ℤ ↥((@FiniteTransport.simplicial ⟨r-1⟩ n).homology
      (ModuleCat.of ℤ ℤ) n) = 2 ^ ℵ₀ ∧
    Module.rank ℚ ↥((source (FiniteTransport.E n) r).homology (ModuleCat.of ℚ ℚ) n) = 2 ^ ℵ₀ ∧
    Module.rank ℚ ↥((@FiniteTransport.simplicial ⟨r-1⟩ n).homology
      (ModuleCat.of ℚ ℚ) n) = 2 ^ ℵ₀ := by
  cases r with
  | zero => omega
  | succ d => exact at_dimension h n d (by omega) hn lo

private theorem rank_positive {X : ModuleCat ℤ} (e : Module.rank ℤ X = 2 ^ ℵ₀) :
    ¬ IsZero X := by
  intro hz
  let _ := ModuleCat.isZero_iff_subsingleton.mp hz
  have a : ℵ₀ < Module.rank ℤ X := (Cardinal.cantor ℵ₀).trans_eq e.symm
  rw [rank_subsingleton'] at a
  exact (not_lt_of_ge zero_le) a

/-- The continuous plot homology in dimension n alone rules out
the full range of connectivity at any basepoint. -/
theorem fails_through_of (h : Obstruction) (n r : ℕ)
    (hr : 2 ≤ r) (hn : 2 ≤ n) (lo : n < 2*(r-1)) (x : Fiber n r) :
    ¬ ∀ i : ℕ, i ≤ 2*n → Subsingleton (π_ i (Fiber n r) x) := by
  intro hv
  have hz := (HTEndpoint.twice_iff n r (by omega) hr x).mp hv n (by omega) le_rfl
  exact rank_positive (transport_ranks_of h n r hr hn lo).1 hz

#print axioms fails_through_of
#print axioms transport_ranks_of
end HTOrbit.G
