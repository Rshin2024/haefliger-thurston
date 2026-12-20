import Peak.GEndpoint
import Peak.MVerified
import Mathlib.LinearAlgebra.Dimension.Subsingleton

/-! # The sharp integral homology threshold for both compact transport models -/
noncomputable section
namespace Peak.G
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
  exact ⟨plots_rank hp, joint_rank hj, plots_rank_Q hp, joint_rank_Q hj⟩

private theorem at_dimension (h : Obstruction) (n d k : ℕ)
    (hd : 0 < d) (hn : 2*d ≤ n) (hk : n ≤ k*d) (hp : 2 ≤ k) : PairRanks n d k :=
  from_shape h ⟨n,d,k,hd,hn,hk,hp⟩

/-- The first and all higher degrees have maximal integral and rational rank.
The hypothesis on k is independent of any lower-degree vanishing. -/
theorem transport_ranks (n r k : ℕ)
    (hr : 2 ≤ r) (hn : 2*(r-1) ≤ n) (hk : n ≤ k*(r-1)) :
    Module.rank ℤ ↥((source (FiniteTransport.E n) r).homology (ModuleCat.of ℤ ℤ) k) = 2 ^ ℵ₀ ∧
    Module.rank ℤ ↥((@FiniteTransport.simplicial ⟨r-1⟩ n).homology
      (ModuleCat.of ℤ ℤ) k) = 2 ^ ℵ₀ ∧
    Module.rank ℚ ↥((source (FiniteTransport.E n) r).homology (ModuleCat.of ℚ ℚ) k) = 2 ^ ℵ₀ ∧
    Module.rank ℚ ↥((@FiniteTransport.simplicial ⟨r-1⟩ n).homology
      (ModuleCat.of ℚ ℚ) k) = 2 ^ ℵ₀ := by
  have hk₂ : 2 ≤ k := by
    apply Nat.le_of_mul_le_mul_right (hn.trans hk)
    omega
  cases r with
  | zero => omega
  | succ d =>
    exact at_dimension (@M.independent_family) n d k (by omega) hn hk hk₂

private theorem rank_positive {X : ModuleCat ℤ} (e : Module.rank ℤ X = 2 ^ ℵ₀) :
    ¬ IsZero X := by
  intro hz
  let _ := ModuleCat.isZero_iff_subsingleton.mp hz
  have a : ℵ₀ < Module.rank ℤ X := (Cardinal.cantor ℵ₀).trans_eq e.symm
  rw [rank_subsingleton'] at a
  exact (not_lt_of_ge zero_le) a

theorem transport_vanishing (n r k : ℕ)
    (hr : 2 ≤ r) (hn : 2*(r-1) ≤ n) (hk : 0 < k) :
    (IsZero ((source (FiniteTransport.E n) r).homology (ModuleCat.of ℤ ℤ) k) ↔
        k*(r-1) < n) ∧
    (IsZero ((@FiniteTransport.simplicial ⟨r-1⟩ n).homology (ModuleCat.of ℤ ℤ) k) ↔
        k*(r-1) < n) := by
  by_cases hkn : k*(r-1) < n
  · exact ⟨iff_of_true (HTRange.continuous_homology n r k hr hk hkn) hkn,
      iff_of_true (HTRange.joint_homology n r k hr hk hkn) hkn⟩
  obtain ⟨a,b,_⟩ := transport_ranks n r k hr hn (not_lt.mp hkn)
  exact ⟨iff_of_false (rank_positive a) hkn, iff_of_false (rank_positive b) hkn⟩

#print axioms transport_ranks
#print axioms transport_vanishing
end Peak.G
