import Range.ACenterDef
import Range.AEst

/-! # The digit layout -/
noncomputable section
namespace HTRange.A.Digits
variable {p n d B L J : ℕ} {s : Params p n d B L J}

def grid (V : Digits s) : Grid p n d B :=
  ⟨s.q,s.pos,s.qlt,s.rate,V.center⟩

end HTRange.A.Digits
