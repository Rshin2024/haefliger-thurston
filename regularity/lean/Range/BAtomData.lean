import Range.BAtom
import Range.GFlag
import Range.TChart

/-! The Boolean partition system for compact chart data. -/
noncomputable section
namespace HTRange
open FiniteTransport

variable {p n r d B : ℕ}

/-- Include every incoming image of every prescribed test in the Boolean
partition, using the chart equations only on the source compactum. -/
def Geo.ArrowData.atomData (D : Geo.ArrowData p n r B)
    (him : ∀ {s t} (a : Arrow s t), Split (D.K t) ((D.chart a).f () '' D.K s))
    (W : Shape p B → Set (Set (E n)))
    (hfin : ∀ s, (W s).Finite)
    (hs : ∀ s S, S ∈ W s → Split (D.K s) S)
    (hfull : ∀ s, D.K s ∈ W s) :
    AtomSystem D.K W (fun {_ _} a => (D.chart a).f ()) :=
  AtomSystem.ofFinite D.K W (fun {_ _} a => (D.chart a).f ()) hfin hs hfull
    D.compact (fun a => ((D.chart a).jets.regular ()).continuous.continuousOn)
    (fun a => (D.chart a).inj ()) him
    (fun s x hx => D.id s x hx) (fun a b x hx => D.trans a b x hx)

namespace Grid
variable (g : Grid p n d B) (hB : 0 < B) (hg : g.Good)

/-- The compact carrier and spatial chart of each shape arrow. -/
def arrowData : Geo.ArrowData p n (d+1) B where
  K s := g.K s.slots
  chart a := a.chart hB hg
  straight a := a.chart_straight hB hg
  maps a := a.chart_mapsTo hB hg
  id s := Arrow.chart_id s hB hg
  trans a b := a.chart_trans b hB hg
  compact s := s.compact hg
  dense s := g.K_dense s.slots
  cover s := s.cover hg

/-- The finite, realized refinement system for any tests on the grid. -/
def atomData (W : Shape p B → Set (Set (E n)))
    (hfin : ∀ s, (W s).Finite)
    (hs : ∀ s S, S ∈ W s → Split (g.K s.slots) S)
    (hfull : ∀ s, g.K s.slots ∈ W s) :
    AtomSystem (g.arrowData hB hg).K W (fun {_ _} a => (a.chart hB hg).f ()) :=
  (g.arrowData hB hg).atomData (fun a => a.chart_split hB hg) W hfin hs hfull

end Grid
end HTRange
