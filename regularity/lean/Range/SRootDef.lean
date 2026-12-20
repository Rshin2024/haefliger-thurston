import Range.SBundle
import Range.SMask
import Range.BRestrict

/-! The reduced label retained on the initial slot. -/
noncomputable section
namespace HTRange.S

variable {n r p B : ℕ} {M : Marks} {g : Grid p n (r-1) B} {z : Seeds n r p M}

def rootLabel (b : Bundle g z) (hg : g.Good) (t : Cell p B p)
    (_h : (0 : Addr p) ∈ t.val.slots) : (Z n r M (g.K t.val.slots)).A :=
  (zKeep n r M (root_split hg t.val)).linear (b.label t)

end HTRange.S
