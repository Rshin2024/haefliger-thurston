import Pair.RBase
import Pair.REmpDefs

/-! # Scalar measurements and their simultaneous coefficient functions -/
noncomputable section
namespace HTPair.R
open MeasureTheory Filter
open scoped Topology

variable {d : Shape} {G Y : Type} [Group G] [TopologicalSpace Y] [MeasurableSpace Y]
    {μ : Measure Y}

structure Theory (w : World d G Y μ) (a : G →* Maps d) where
  U : Fin d.p → G → C(Y,ℝ) → Weight d
  uniform : ∀ g, uniformD (a g)
  stable : ∀ i b W, signal (U i b W)
  add : ∀ i b W V, U i b (W + V) = U i b W + U i b V
  smul : ∀ i b (r : ℝ) W, U i b (r • W) = r • U i b W
  weak : ∀ i b W (k : Weight d), lip k →
    Tendsto (fun m => ∫ x, k m x * U i b W m x) atTop (𝓝 0)
  gram : ∀ i j b c W V, Tendsto (fun m => ∫ x, U i b W m x * U j c V m x)
    (hyperfilter ℕ).toFilter
    (𝓝 (if i = j then ∫ y, w.weight b y * w.tag b c y * W y * V y ∂μ else 0))
  move : EmpLaw w a U

variable {w : World d G Y μ} {a : G →* Maps d}

structure Values (T : Theory w a) where
  V : G → Fin d.p → Y → G → Tensor d
  V_meas : ∀ g i b j, Measurable (fun y => V g i y b j)
  mem : ∀ g i b j, MemLp (fun y => V g i y b j) 2 μ
  integrable : ∀ g i b j, Integrable (fun y => V g i y b j) μ
  pair : ∀ g i b j W, Tendsto (fun m => ∫ x, form (a g m) x j * T.U i b W m x)
    (hyperfilter ℕ).toFilter (𝓝 (∫ y, V g i y b j * W y ∂μ))
  V_tie : ∀ g i b c, ∀ᵐ y ∂μ, w.tie y b c → V g i y b = V g i y c
  energy : ∀ g i j, ∃ u : Y → ℝ, Integrable u μ ∧ ∀ᵐ y ∂μ, ∀ S : Finset G,
    (∀ b ∈ S, ∀ c ∈ S, w.tie y b c → b = c) →
      (∑ b ∈ S, (V g i y b j)^2) ≤ u y

end HTPair.R
