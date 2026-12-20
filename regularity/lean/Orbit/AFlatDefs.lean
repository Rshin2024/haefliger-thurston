import Orbit.Base

/-! The scalar cocycle required by the bar construction. -/
noncomputable section
namespace HTOrbit
open Filter
open scoped Topology

variable {d : Shape}

def forms (g : Maps d) : Probe d := fun n => form (g n)

def flat (U : Probe d) : Prop :=
  ∃ A : E d → Tensor d, Continuous A ∧ err (U - (fun _ => A))


def CHead (F f : Maps d) (p : D d) (r : Maps d) (ε : ℕ → ℝ) : Prop :=
  uniformD F ∧ uniformD f ∧ uniformD (fun _ => p) ∧ uniformD r ∧
  (∀ n, F n = r n * (p * f n)) ∧
  (∀ n x, p x = x ∨ f n x = x) ∧
  (∀ n x, r n x = x ∨ (p * f n) x = x) ∧
  (∀ n, Critical.Small (d.d+1) 1 (ε n) (r n)) ∧ Tendsto ε atTop (𝓝 0)

end HTOrbit
