import Pair.BTest
import Pair.BSubgroup
import Pair.BDetect
import Pair.LCoeffs

/-! # A normalized cochain detecting every prescribed two-color experiment -/
noncomputable section
namespace HTPair.B
open MeasureTheory

variable {G : Type} [Group G] [Countable G] {d : Shape} {P : Dynamics d G}
    {F : Fin d.p → G} {flatG : G → Prop}

theorem detect_of_data (hc : ∀ i j, F i * F j = F j * F i)
    (data : TensorData P F flatG)
    (hr : HTOrbit.V.Rows P.space data.coeffs.K)
    (hK : ∀ j : G × Fin d.p, ∀ᵐ x ∂P.measure,
      ∀ a : G, data.coeffs.K j x a = data.coeffs.Kraw j x a) :
    Detect F flatG := by
  obtain ⟨T⟩ := test_of_coeffs data.coeffs hr hK
  exact T.detect hc

end HTPair.B

