import Range.RSystem
import Range.BChartCuts

/-! # Compatibility of the system maps with the atom projections -/
noncomputable section
namespace HTRange.R
open FiniteTransport

variable {p n r B : ℕ} (hr : 1 ≤ r) (hB : 0 < B) (D : Geo.ArrowData p n r B)
  {W : Shape p B → Set (Set (E n))}
  (A : AtomSystem D.K W (fun {_ _} a => (D.chart a).f ())) (M : Marks)
  {s t : Shape p B}

theorem system_keep (a : Arrow s t) (S : Set (A.ι s))
    {m : ℕ} {x : (Z n r M (D.K s)).A} (hx : x ∈ (Z n r M (D.K s)).grade m) :
    ((system hr hB D A M).push a).linear ((((A.P s).cuts r M).keep S).linear x) =
      (((A.P t).cuts r M).keep ((A.refines a).imageMask S)).linear
        (((system hr hB D A M).push a).linear x) :=
  (A.refines a).chart_keep (F := D.chart a) hr M S hx

theorem system_mixed_push (a : Arrow s t)
    {m : ℕ} {x : (Z n r M (D.K s)).A} (hx : x ∈ (Z n r M (D.K s)).grade m)
    (hm : ((A.P s).cuts r M).Mixed x) :
    ((A.P t).cuts r M).Mixed (((system hr hB D A M).push a).linear x) :=
  (A.refines a).chart_mixed (F := D.chart a) hr M hx hm

end HTRange.R
