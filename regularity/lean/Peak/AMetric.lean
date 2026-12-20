import Peak.AInput
import Peak.ADot
import Peak.CSignal

/-! Quantities obtained by evaluating each finite packet. -/
noncomputable section
namespace Peak.A
open Filter

variable {d : Shape} {ι L : Type}

def mass (P : Packet d ι L) (l : L) : ℝ := limUnder uf (P.μ l)

def coeff (P : Packet d ι L) (l : L) (g : Maps d) (i : Fin d.p) (a : ι) : ℝ :=
  tdot (forms g) (P.U i l a) / mass P l

open scoped Classical in
def cost (P : Packet d ι L) [Fintype ι] (l : L) (g : Maps d) (i : Fin d.p) : ℝ :=
  ∑ a, if P.rep l a = a then P.t l a ^ (d.p - 2) * (coeff P l g i a)^2 else 0

end Peak.A
