import Range.CData

/-! # A common support for the input after conjugation -/

namespace HTRange.C
open FiniteTransport Critical.Shift Metric

variable {n r k : ℕ} {M : Marks}

def UnitX (x : XObj n r Set.univ k) : Prop :=
  ∀ s, Supported (closedBall (0 : E n) 1) (x.val.val s)

def UnitY (x : YObj n r M Set.univ k) : Prop :=
  UnitX x.base ∧ ∀ i l, UnitX (x.entry i l)

end HTRange.C
