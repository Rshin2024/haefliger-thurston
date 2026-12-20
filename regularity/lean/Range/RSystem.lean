import Range.RSystemCore
import Range.LChart

/-! # The model system associated to compatible compact atoms -/
noncomputable section
namespace HTRange.R
open FiniteTransport FiniteOrderTools.Placement.Linear

variable {p n r B : ℕ}

/-- At each shape use the marked exterior quotient on its compact arrangement.
An arrow transports that quotient by its static chart. -/
def system (hr : 1 ≤ r) (hB : 0 < B) (D : Geo.ArrowData p n r B)
    {W : Shape p B → Set (Set (E n))}
    (A : AtomSystem D.K W (fun {_ _} a => (D.chart a).f ())) (M : Marks) : System p B :=
  systemOfPush hB D A M (fun {_ _} a => zChart hr M (D.chart a) (D.maps a))
    (fun s {_} x => zChart_id hr (D.chart (Arrow.id s)) (D.maps (Arrow.id s)) (D.id s) x)
    (fun {_ _ _} a b {_} x => zChart_comp hr (D.chart a) (D.maps a) (D.chart b) (D.maps b)
      (D.chart (a.trans b)) (D.maps (a.trans b)) (fun z hz => (D.trans a b z hz).symm) x)

end HTRange.R
