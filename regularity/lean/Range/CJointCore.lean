import Range.Base
import FiniteDirect.TransportFamily
import FiniteDirect.TransportHomology

/-! Joint maps can be restricted by first forming their transports, then basing at vertex zero. -/

noncomputable section
namespace HTRange
open Critical.Component FiniteTransport
open FiniteDirect (order)

variable [FiniteDirect.Regularity] {n j k : ℕ}

/-- The plot pullback uses a new based vertex, exactly the source of the restricted transport. -/
theorem joint_plot_pull {x : Plot (E n) order k} (hx : Joint x.val)
    (u : Fin (j+1) → Fin (k+1)) : Joint (x.pull u).val :=
  ((hx.valid x.regular).restrict u).joint (origin j)

/-- Place a two-ended transport in the continuous based plot model. -/
def jointBasedPlot (t : Simplex n k) : XObj n order Set.univ k := by
  let x : Plot (E n) order k := {
    val := t.property.perm (origin k)
    regular := t.property.family (origin k)
    start := t.property.perm_self (origin k) }
  refine ⟨x, ?_⟩
  obtain ⟨R,hR⟩ := x.regular.support
  exact ⟨Metric.closedBall (0 : E n) R, isCompact_closedBall _ _, Set.subset_univ _, hR⟩

theorem jointBasedPlot_joint (t : Simplex n k) : Joint (jointBasedPlot t).val.val :=
  t.property.joint (origin k)

theorem jointBasedPlot_pull (u : Fin (j+1) → Fin (k+1)) (t : Simplex n k) :
    (jointBasedPlot (FiniteTransport.take u t)).val = (jointBasedPlot t).val.pull u := by
  apply Plot.ext
  intro s
  apply Equiv.ext
  intro x
  exact (t.property.composition (stdSimplex.map u (origin j)) (origin k)
    (stdSimplex.map u s) x).symm

/-- Reading transports from a based plot cancels the common right rebasing factor. -/
theorem joint_ofFamily_pull (u : Fin (j+1) → Fin (k+1)) (x : Plot (E n) order k) :
    ofFamily (x.pull u).val = FiniteTransport.restrict u (ofFamily x.val) := by
  funext a b y
  change ((x.pull u).val b * ((x.pull u).val a)⁻¹) y =
    (x.val (stdSimplex.map u b) * (x.val (stdSimplex.map u a))⁻¹) y
  simp [Plot.pull, Plot.normalize, mul_assoc]

theorem jointBasedPlot_recover (t : Simplex n k) :
    ofFamily (jointBasedPlot t).val.val = t.val :=
  t.property.recover (origin k)

end HTRange
