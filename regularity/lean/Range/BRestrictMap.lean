import Range.BRestrictCore
import Range.MModel

/-! The clopen restriction map for the exterior quotient. -/
noncomputable section
namespace HTRange
open FiniteOrderTools.Placement.Linear FiniteTransport

variable {n r j k : ℕ} {M : Marks} {U W : Set (E n)}

private theorem patch_base (h : Split U W) :
    (xBase n r U k).restrict h = xBase n r W k := by
  apply XObj.ext
  intro s
  apply Equiv.ext
  intro a
  by_cases ha : a ∈ W
  · rw [XObj.restrict_in _ h s ha]
    rfl
  · rw [XObj.restrict_out _ h s ha]
    rfl

theorem YObj.restrict_yBase (h : Split U W) :
    (yBase n r M U k).restrict h = yBase n r M W k :=
  YObj.ext (patch_base h) (fun _ _ => patch_base h)

theorem YObj.restrict_pull (x : YObj n r M U k) (h : Split U W)
    (u : Fin (j+1) → Fin (k+1)) :
    (x.pull u).restrict h = (x.restrict h).pull u :=
  YObj.ext (x.base.restrict_pull h u) (fun i l => (x.entry i l).restrict_pull h u)

def zRestrict (n r : ℕ) (M : Marks) {U W : Set (E n)} (h : Split U W) :
    Model.Map (Z n r M U) (Z n r M W) where
  f x := ZObj.restrict x h
  based k := congrArg YObj.cls (YObj.restrict_yBase h)
  pull x u := by
    induction x using Quotient.inductionOn with
    | _ y => exact congrArg YObj.cls (y.restrict_pull h u)

theorem zRestrict_cls (x : YObj n r M U k) (h : Split U W) :
    (zRestrict n r M h).f x.cls = (x.restrict h).cls := rfl

end HTRange
