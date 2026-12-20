import Disproof.Defs

/-! Detection of a commuting pair of uniformly bounded sequences by an ordinary
real bar cocycle. The fixed and vanishing parts are disjoint from the waves. -/
noncomputable section
namespace HTNegative
open Filter
open scoped Topology

def CCocycle (ω : Maps → Maps → ℝ) : Prop :=
  ∀ f g h : Maps, uniformD f → uniformD g → uniformD h →
    ω f g + ω (f*g) h = ω f (g*h) + ω g h

def CHead (F f : Maps) (p : D) (r : Maps) (ε : ℕ → ℝ) : Prop :=
  uniformD F ∧ uniformD f ∧ uniformD (fun _ => p) ∧ uniformD r ∧
  (∀ n, F n = r n * (p * f n)) ∧
  (∀ n x, p x = x ∨ f n x = x) ∧
  (∀ n x, r n x = x ∨ (p * f n) x = x) ∧
  (∀ n, Critical.Small 2 1 (ε n) (r n)) ∧ Tendsto ε atTop (𝓝 0)

def CDetect : Prop :=
  ∀ (F G f g : Maps) (p q : D) (r s : Maps) (ε ε' : ℕ → ℝ) (u v : Seq),
    CHead F f p r ε → CHead G g q s ε' →
    (∀ n x, F n x = x ∨ G n x = x) →
    Waves u v → Near f g u v →
    ∃ ω : Maps → Maps → ℝ, CCocycle ω ∧ ω F G ≠ ω G F

end HTNegative
