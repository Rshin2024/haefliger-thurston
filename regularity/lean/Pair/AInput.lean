import Pair.Profile

/-! Marked data for each countable group of letters in a filling problem. -/
noncomputable section
namespace HTPair
open Filter Metric
variable {d : Shape}

def Trial (f : Fin d.p → Maps d) : Prop :=
  ∀ (G : Type) [Group G] [Countable G] (a : G →* Maps d),
    (∀ g, uniformD (a g)) →
    (∃ R : ℝ, ∀ g m, Critical.Shift.Supported (closedBall (0:E d) R) (a g m)) →
    ∀ F : Fin d.p → G, (∀ i, flat (forms (a (F i)) - forms (f i))) →
      ∃ P : Dynamics d G, Nonempty (TensorData P F (fun g => flat (forms (a g))))

def Experiment (f : Fin d.p → Maps d) : Prop :=
  ∀ N : ℕ → ℕ, Tendsto N atTop atTop → Trial (fun i => f i ∘ N)

end HTPair
