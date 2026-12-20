import Range.CJointCore
import Range.MX
import FiniteDirect.StripSupport
import FiniteDirect.BoxCompact

/-! The joint part of the compactly supported plot model and its transport retraction. -/

noncomputable section
namespace HTRange
open FiniteOrderTools FiniteTransport
open FiniteDirect (order)

variable [FiniteDirect.Regularity] {n k p : ℕ}

/-- Jointly extendible finite-order families inside the continuous spatial jet model. -/
def jointPart (n : ℕ) : Strip.Part (strip (X n order Set.univ)) where
  mem x := Joint x.val.val
  stable u x hx := joint_plot_pull (x := x.val) hx u

theorem jointPart_mem (x : XObj n order Set.univ k) :
    (jointPart n).mem x ↔ Joint x.val.val := Iff.rfl

/-- First-vertex transport viewed as a based jointly regular plot. -/
def jointSection (n : ℕ) : Strip.Map (Box.transports n) (jointPart n).obj where
  app t := ⟨jointBasedPlot t, jointBasedPlot_joint t⟩
  natural u t := Subtype.ext (Subtype.ext (jointBasedPlot_pull u t))

/-- Recover two-ended transport from the based family. -/
def jointProjection (n : ℕ) : Strip.Map (jointPart n).obj (Box.transports n) where
  app x := ⟨ofFamily x.val.val.val,
    (show Joint x.val.val.val from x.property).valid x.val.val.regular⟩
  natural u x := Subtype.ext (joint_ofFamily_pull u x.val.val)

theorem joint_retract (t : (Box.transports n).simplex k) :
    (jointProjection n).app ((jointSection n).app t) = t :=
  Subtype.ext (jointBasedPlot_recover t)

theorem joint_section (x : (jointPart n).obj.simplex k) :
    (jointSection n).app ((jointProjection n).app x) = x := by
  apply Subtype.ext
  apply XObj.ext
  intro s
  change x.val.val.val s * (x.val.val.val (Critical.Component.origin k))⁻¹ = _
  rw [x.val.val.start, inv_one, mul_one]

/-- A filling supported in the joint part gives an actual compact transport filling. -/
theorem transports_of_joint (h : (jointPart n).AcyclicOn p) :
    Strip.Acyclic (Box.transports n) p :=
  (Strip.Part.acyclic_iff.mp h).retract (jointSection n) (jointProjection n)
    (fun _ t => joint_retract t)

theorem joint_acyclic_iff :
    (jointPart n).AcyclicOn p ↔ Strip.Acyclic (Box.transports n) p :=
  ⟨transports_of_joint, fun h => Strip.Part.acyclic_iff.mpr
    (h.retract (jointProjection n) (jointSection n) (fun _ x => joint_section x))⟩

end HTRange
