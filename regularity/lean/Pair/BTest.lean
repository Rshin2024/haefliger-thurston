import Pair.BSelected
import Pair.BConull
import Pair.BRawTie
import Pair.VSelection

/-! # Two scalar cocycles from a measured covector profile -/
noncomputable section
namespace HTPair.B
open MeasureTheory

variable {G : Type} [Group G] [Countable G] {d : Shape} {P : Dynamics d G}
    {F : Fin d.p → G} {flatG : G → Prop} (D : Coeffs P F flatG)

theorem laws_in_window (u : G) :
    ∀ᵐ x ∂P.measure, WindowLaws D u x.1 x.2 :=
  window_ae P (fun y q => LawsAt D (P.T u y) q) (laws_ae D u)

theorem test_of_coeffs (hr : HTOrbit.V.Rows P.space D.K)
    (hK : ∀ j : G × Fin d.p, ∀ᵐ x ∂P.measure, ∀ a : G, D.K j x a = D.Kraw j x a) :
    Nonempty (Test F flatG) := by
  have he := good_ae D P.lift_preserve hK (laws_in_window D)
  obtain ⟨C,hC,hE,hgood⟩ := good_set D he
  obtain ⟨c,_,hc,_,hB,_⟩ := P.b_bounds
  have hm : MeasurableSet {y | c ≤ P.b y} :=
    measurableSet_le measurable_const P.b_meas
  obtain ⟨y,hy,W,hW⟩ := V.selection G (G × Fin d.p) P.space D.K hr
    P.fiber _ hm hB C hC hE
  exact (raw_of_selected (D := D) (hgood y) hc hy hW (Classical.arbitrary (Freq d))).nonempty

#print axioms test_of_coeffs
end HTPair.B

