import Orbit.VSelection
import Mathlib.MeasureTheory.Measure.Prod

/-! # The additional fiber used to average a selected orbit column -/
noncomputable section
namespace HTPair.V
open HTOrbit.V MeasureTheory
open scoped ENNReal

variable {G J Y Z : Type} [Group G] [MeasurableSpace Y] [MeasurableSpace Z]

structure Fiber (s : Space G) (ν : Measure Y) (σ : Measure Z) where
  point : Y × Z → s.X
  point_meas : Measurable point
  push : Measure.map point (ν.prod σ) ≤ s.μ
  tie : Y → G → G → Prop
  same : ∀ y z a b, s.tie (point (y,z)) a b ↔ tie y a b
  weight : G → Y → Z → ℝ
  weight_meas : ∀ a y, Measurable (weight a y)
  weight_sq : ∀ a y, Integrable (fun z => (weight a y z)^2) σ
  bound : ∃ C : ℝ, 0 < C ∧ ∀ a y, (∫ z, (weight a y z)^2 ∂σ) ≤ C

variable {s : Space G} {ν : Measure Y} {σ : Measure Z}

def Fiber.raw (f : Fiber s ν σ) (K : J → s.X → G → ℝ)
    (j : J) (u : G) (y : Y) (z : Z) (b : G) : ℝ :=
  f.weight u y z * K j (s.T u (f.point (y,z))) (b * u⁻¹)

end HTPair.V
