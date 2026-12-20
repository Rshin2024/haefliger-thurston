import Pair.RGatherLaws
import Pair.RConull

/-! # Restricting the coefficient data to an actual measured action

The restricted points carry all identities simultaneously. The ambient
change of measure and positive level set pass to the invariant subtype. -/
noncomputable section
namespace HTPair.R
open MeasureTheory

variable {d : Shape} {G Y : Type} [Group G] [TopologicalSpace Y] [MeasurableSpace Y]
  [T2Space Y] [SecondCountableTopology Y] [BorelSpace Y] {μ : Measure Y} [IsFiniteMeasure μ]

/-- The spatial laws hold at each point of the new carrier. The
frequency variable will be introduced only after this restriction. -/
def World.toDynamics (W : World d G Y μ) {L : G → ℝ}
    (C : Conull μ W.T) (hL : ∀ g, 0 < L g) (hC : ∀ y : C.S, Laws W L y.val) :
    Dynamics d G where
  Y := C.S
  μ := C.measure
  T := C.act
  T_one y := Subtype.ext (W.T_one y.val)
  T_mul g h y := Subtype.ext (W.T_mul g h y.val)
  T_meas := C.act_meas (fun g => (W.T_cont g).measurable)
  A g y := W.A g y.val
  A_cont g := (W.A_cont g).comp continuous_subtype_val
  det_meas g :=
    (ContinuousLinearMap.continuous_det.comp (W.A_cont g)).measurable.comp
      measurable_subtype_coe
  A_pos g y := (hC y).A_pos g
  A_mul g h y := (hC y).A_mul g h
  A_one y := (hC y).A_one
  A_bound g := ⟨L g, hL g, fun y => (hC y).A_bound g⟩
  change := C.change (J := fun g y => (W.A g y).det)
    (fun g => (W.T_cont g).measurable)
    (fun g => (ContinuousLinearMap.continuous_det.comp (W.A_cont g)).measurable)
    W.change
  tie y := W.tie y.val
  tie_meas a b := (W.tie_meas a b).preimage measurable_subtype_coe
  tie_equiv y := (hC y).tie_equiv
  tie_left y := (hC y).tie_left
  tie_shift y := (hC y).tie_shift
  tie_T {y _ _} e := Subtype.ext ((hC y).tie_T e)
  tie_A {y _ _} e := (hC y).tie_A e
  b y := W.weight 1 y.val
  b_meas := (W.weight 1).continuous.measurable.comp measurable_subtype_coe
  b_bounds := by
    obtain ⟨c, B, hc, hB, hmass, hbound⟩ := W.b_bounds
    exact ⟨c, B, hc, hB, C.level_pos (b := W.weight 1) hmass, fun y => hbound y.val⟩

end HTPair.R
