import FiniteCritical.GridRegular
import FiniteCritical.ReproduceDefs

/-! The estimates for each individual active smoothing operator. -/

namespace Critical.Cover
open Critical.Overlap Critical.Reproduce MeasureTheory

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X]
    {ν : Measure X} {I : Type*} {O : Set X} {r M : ℕ} {K : ℝ}

/-- Bound on the local errors, with one common polynomial A at x. -/
def ActiveBound (P : Grid I O r M K) (W : Kernel ν r) (f A : X → X) (x : X) (b : ℝ) :
    Prop :=
  ∀ q ∈ P.active x, ∀ j ≤ r,
    ‖iteratedFDeriv ℝ j (W.S (P.side q) f - A) x‖ ≤ b * depth O x ^ (r-j)

/-- The kernel cost, including side, depth and volume comparison. -/
noncomputable def cost (W : Kernel ν r) : ℝ :=
  W.C * 5^r * 10^(Module.finrank ℝ X) * 2^(Module.finrank ℝ X+r) * 2^r

end Critical.Cover
