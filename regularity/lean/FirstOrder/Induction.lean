import FirstOrder.RInterface
import FirstOrder.MJoint

/-! # Strong induction over all countable sets of order-one transports

The reduction produces a single finite relation on a larger set of
indices. Its evaluation proves vanishing in the original array.
The two operations use strictly lower degrees only. The last map
reads an ordinary compactly supported transport on a singleton.
-/
noncomputable section
namespace HTFirst
open FiniteOrderTools

def ReduceAll : Prop :=
  ∀ {n p : ℕ} {I : Type} [Countable I],
    0 < n → 0 < p → Lower n p → ∀ z : (X n I).complex.cycles p,
      Nonempty (Relation n p I z)

def EvaluateAll : Prop :=
  ∀ {n p : ℕ} [NeZero n] {I : Type} [Countable I] {z : (X n I).complex.cycles p},
    Relation n p I z → Lower n p → 0 < p → z.val ∈ (X n I).complex.bounds p

theorem array_induction (reduce : ReduceAll) (evaluate : EvaluateAll)
    (n : ℕ) (hn : 0 < n) (p : ℕ) :
    ∀ I : Type, ∀ [Countable I], Subsingleton ((X n I).complex.H p) := by
  let _ : NeZero n := ⟨Nat.ne_of_gt hn⟩
  induction p using Nat.strongRecOn with
  | ind p ih =>
    intro I _
    rcases Nat.eq_zero_or_pos p with h|hp
    · subst p
      exact h_zero n I
    have low : Lower n p := fun J _ j hj => ih j hj J
    apply ((X n I).complex.vanishes p).mpr
    intro x hx
    let z : (X n I).complex.cycles p := ⟨x,hx⟩
    obtain ⟨r⟩ := reduce hn hp low z
    exact evaluate r low hp

theorem transport_induction (reduce : ReduceAll) (evaluate : EvaluateAll)
    (n : ℕ) (hn : 0 < n) (N : ℕ) :
    Strip.Acyclic (FiniteTransport.Box.transports n) N :=
  joint_of_singleton n (fun p _ => array_induction reduce evaluate n hn p Unit) N

end HTFirst
