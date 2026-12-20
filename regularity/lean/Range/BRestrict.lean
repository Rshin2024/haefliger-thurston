import Range.BRestrictMap
import Range.BIncl

/-! Restriction and extension by identity for the exterior quotient. -/
noncomputable section
namespace HTRange
open FiniteOrderTools.Placement.Linear FiniteTransport

variable {n r k : ℕ} {M : Marks} {U W : Set (E n)}

def zKeep (n r : ℕ) (M : Marks) {U W : Set (E n)} (h : Split U W) :
    Model.Map (Z n r M U) (Z n r M U) :=
  (zIncl n r M h.sub).comp (zRestrict n r M h)

theorem zKeep_cls (x : YObj n r M U k) (h : Split U W) :
    (zKeep n r M h).f x.cls = ((x.restrict h).incl h.sub).cls := rfl

end HTRange
