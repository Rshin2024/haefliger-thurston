import Orbit.RGatherLaws
import Orbit.RConull

/-! # Restricting the coefficient data to an actual measured action

The restricted points carry all identities simultaneously. The ambient
change of measure and the chosen integrable energy bounds descend along
the inclusion of the invariant set. -/
noncomputable section
namespace HTOrbit.R
open MeasureTheory

variable {d : Shape} {G Y : Type} [Group G] [TopologicalSpace Y] [MeasurableSpace Y]
  [BorelSpace Y] {μ : Measure Y} [IsFiniteMeasure μ]
  {W : World d G Y μ} {F : Fin d.p → G} {flatG : G → Prop}

/-- The invariant subtype itself is the point space of the profile. -/
def RData.toProfile (R : RData W F flatG) {L : G → ℝ}
    {w : G → Fin d.p → Ind d → Y → ℝ} (C : Conull μ W.T)
    (hL : ∀ g, 0 < L g) (hw : ∀ g i j, Integrable (w g i j) μ)
    (hC : ∀ y : C.S, Laws R L w y.val) : Profile d G F flatG where
  Y := C.S
  μ := C.measure
  T := C.act
  T_one y := Subtype.ext (W.T_one y.val)
  T_mul g h y := Subtype.ext (W.T_mul g h y.val)
  T_meas := C.act_meas (fun g => (W.T_cont g).measurable)
  A g y := W.A g y.val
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
  V g i y := R.V g i y.val
  V_meas g i a j := (R.V_meas g i a j).comp measurable_subtype_coe
  V_tie g i {y _ _} e := (hC y).V_tie g i e
  V_mul g h i y := (hC y).V_mul g h i
  V_flat g hg i y := (hC y).V_flat g hg i
  energy g i j :=
    ⟨fun y => w g i j y.val, C.integrable (hw g i j), fun y => (hC y).energy g i j⟩
  b y := W.weight 1 y.val
  b_meas := (W.weight 1).continuous.measurable.comp measurable_subtype_coe
  b_bounds := by
    obtain ⟨c, B, hc, hB, hmass, hbound⟩ := W.b_bounds
    exact ⟨c, B, hc, hB, C.level_pos (b := W.weight 1) hmass, fun y => hbound y.val⟩
  hit i j y := (hC y).hit i j
  miss i j y := (hC y).miss i j

end HTOrbit.R
