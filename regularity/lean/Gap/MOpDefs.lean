import Gap.MAction
import Gap.MActor
import Gap.MMeanOp

/-! # The first average and the two-letter average -/
noncomputable section
namespace Gap
variable {I : Type} [Fintype I]

def Q (p : ℕ) (M : I → Mat ℤ) (o : I) : Op :=
  meanOp fun i => V (actor p M o i)

def P (p : ℕ) (M : I → Mat ℤ) : Op :=
  meanOp fun i : I × I => V (actor p M i.1 i.2)

end Gap
