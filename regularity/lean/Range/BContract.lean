import Range.BBinaryContract
import Range.BUnion
import Range.MCech

/-! A local carrier contraction from the lower-degree induction hypothesis. -/
noncomputable section
namespace HTRange
open FiniteTransport

variable {n r p : ℕ} {U : Set (E n)} {ι : Type} [Finite ι]

/-- The mixed-chain correction in the compact carrier calculation requires
lower vanishing only on the open pieces of the target. -/
theorem Partition.contract (P : Partition U ι) (hr : 1 ≤ r) (low : Lower n r p)
    (M : Marks) (hU : ∀ i, BallUnion r (P.part i)) :
    Nonempty (R.Contract (P.cuts r M) p) :=
  P.contract_of M (fun i => ballUnion_acyclic hr (lower_Z low) M (hU i))

end HTRange
