import Pair.RRestrictCore
import Pair.RData
import Pair.RGather

/-! # Coefficients on the restricted spatial dynamics and the frequency window -/
noncomputable section
namespace HTPair.R
open MeasureTheory

variable {d : Shape} {G Y : Type} [Group G] [TopologicalSpace Y] [MeasurableSpace Y]
  [T2Space Y] [SecondCountableTopology Y] [BorelSpace Y] {μ : Measure Y} [IsFiniteMeasure μ]
  {W : World d G Y μ} {F : Fin d.p → G} {flatG : G → Prop}

/-- Only the spatial variable is restricted. The tensor equalities and
integrable majorants pull back along the product inclusion. -/
def RData.toTensorData (R : RData W F flatG) {L : G → ℝ}
    (C : Conull μ W.T) (hL : ∀ g, 0 < L g) (hC : ∀ y : C.S, Laws W L y.val) :
    TensorData (W.toDynamics C hL hC) F flatG where
  V g i y a q := R.V g i (y.val, q) a
  V_meas g i a j := (R.V_meas g i a j).comp (C.prod_inclusion d).measurable
  V_tie g i a b := C.prod_ae (R.V_tie g i a b)
  V_mul g h i a := C.prod_ae (R.V_mul g h i a)
  V_flat g hg i a := C.prod_ae (R.V_flat g hg i a)
  energy g i j := by
    obtain ⟨w, hw, he⟩ := R.energy g i j
    exact ⟨fun x => w (x.1.val, x.2), C.prod_integrable hw, C.prod_ae he⟩
  hit i j a := C.prod_ae (R.hit i j a)
  miss i j a := C.prod_ae (R.miss i j a)
  long g i a := C.prod_ae (R.long g i a)

/-- The common invariant spatial carrier supports the two-color data. -/
theorem RData.profile [Countable G] (R : RData W F flatG) :
    ∃ P : Dynamics d G, Nonempty (TensorData P F flatG) := by
  obtain ⟨L, C, hL, hC⟩ := W.gather
  exact ⟨W.toDynamics C hL hC, ⟨R.toTensorData C hL hC⟩⟩

end HTPair.R
