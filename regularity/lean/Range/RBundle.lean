import Range.RAmbient
import Range.RSystemCuts
import Range.RGTransfer
import Range.BContract
import Range.RAgg

/-! The concrete chart atlas inherits the incidence law and the reverse
support maps from the compatible atom systems on the compact sets. -/
noncomputable section
namespace HTRange.R
open FiniteTransport FiniteOrderTools.Placement.Linear

variable {p n r B k m : ℕ} {ρ : ℝ}
  (hr : 1 ≤ r) (hB : 0 < B) (D : Geo.ArrowData p n r B)
  {W : Shape p B → Set (Set (E n))}
  (A : AtomSystem D.K W (fun {_ _} a => (D.chart a).f ()))
  (M : Marks) (low : Lower n r p) (L : Geo.Local D A ρ)

def atlas : Atlas (system hr hB D A M) ρ where
  atoms := A.ι
  P s := (A.P s).cuts r M
  mixed _ _ := Iff.rfl
  push_mixed := by
    intro s t a m x hx hm
    exact system_mixed_push hr hB D A M a hx hm
  image a := (A.refines a).imageMask
  push_keep := by
    intro s t a u m x hx
    exact system_keep hr hB D A M a u hx
  L c := Z n r M (L.V c)
  Q c := (L.P c).cuts r M
  T c := Classical.choice ((L.P c).contract hr low M (L.balls c))
  G := revG L M
  Gcomp := revG_comp L M
  Gkeep := revG_keep L M
  J c := zIncl n r M (Set.subset_univ (L.V c))
  read := revG_incl L M

end HTRange.R
