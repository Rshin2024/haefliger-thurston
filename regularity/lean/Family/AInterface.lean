import Family.Base

/-! The scalar cocycle required by the bar construction. -/
noncomputable section
namespace HTFamily
open Filter
open scoped Topology

variable {d : ℕ}

def forms (g : Maps d) : Probe d := fun n => form (g n)

def flat (U : Probe d) : Prop :=
  ∃ A : E d → Tensor d, Continuous A ∧ err (U - (fun _ => A))

def CCocycle (ω : Maps d → Maps d → ℝ) : Prop :=
  ∀ f g h, uniformD f → uniformD g → uniformD h →
    ω f g + ω (f*g) h = ω f (g*h) + ω g h

def CHead (F f : Maps d) (p : D d) (r : Maps d) (ε : ℕ → ℝ) : Prop :=
  uniformD F ∧ uniformD f ∧ uniformD (fun _ => p) ∧ uniformD r ∧
  (∀ n, F n = r n * (p * f n)) ∧
  (∀ n x, p x = x ∨ f n x = x) ∧
  (∀ n x, r n x = x ∨ (p * f n) x = x) ∧
  (∀ n, Critical.Small (d+1) 1 (ε n) (r n)) ∧ Tendsto ε atTop (𝓝 0)

def GDetect (d : ℕ) : Prop :=
  ∀ (F G f g : Maps d) (Z : Weight d) (T : Fin 2 → Maps d → Probe d),
    uniformD F → uniformD G → uniformD f → uniformD g →
    (∀ n x, F n x = x ∨ G n x = x) →
    flat (forms F - forms f) → flat (forms G - forms g) → Experiment f g Z T →
    ∃ ω, CCocycle ω ∧ ω F G ≠ ω G F ∧
      ∀ a b, uniformD a → uniformD b → flat (forms b) → ω a b = 0

end HTFamily
