import Orbit.PForm

noncomputable section
namespace HTOrbit.P
open Metric

abbrev Template (X : Type) [PseudoMetricSpace X] (C : ℝ) := {H : X → ℝ //
  (∀ z, |H z| ≤ C) ∧ (∀ z z', |H z - H z'| ≤ C * dist z z')}

def actorClose {d : Shape} (f g : D d) (R : ℝ) (n : ℕ) :=
  ∀ x ∈ closedBall (0 : E d) R,
    dist (f x) (g x) ≤ (wh n ^ 12)⁻¹ ∧
    ‖fderiv ℝ (f : E d → E d) x - fderiv ℝ (g : E d → E d) x‖ ≤ (wh n ^ 6)⁻¹

end HTOrbit.P
