import Pair.AFlatDefs
import Pair.Frequency

/-! The spatial marks of a two-color family and their action. -/
noncomputable section
namespace HTPair
open MeasureTheory
open scoped ENNReal

variable {d : Shape}

def pull (A : Matrix d) (V : Tensor d) : Tensor d :=
  fun i => ∑ j : Ind d, (∏ l : Fin d.d, (A (basis (i l))) (j l)) * V j

structure Dynamics (d : Shape) (G : Type) [Group G] where
  Y : Type
  [top : TopologicalSpace Y]
  [t2 : T2Space Y]
  [second : SecondCountableTopology Y]
  [meas : MeasurableSpace Y]
  [borel : BorelSpace Y]
  μ : Measure Y
  [fin : IsFiniteMeasure μ]
  T : G → Y → Y
  T_one : ∀ y, T 1 y = y
  T_mul : ∀ g h y, T (g*h) y = T g (T h y)
  T_meas : ∀ g, Measurable (T g)
  A : G → Y → Matrix d
  A_cont : ∀ g, Continuous (A g)
  det_meas : ∀ g, Measurable (fun y => (A g y).det)
  A_pos : ∀ g y, 0 < (A g y).det
  A_mul : ∀ g h y, A (g*h) y = A g (T h y) * A h y
  A_one : ∀ y, A 1 y = 1
  A_bound : ∀ g, ∃ R : ℝ, 0 < R ∧ ∀ y,
    ‖A g y‖ ≤ R ∧ (A g y).det ≤ R ∧ (A g y).det⁻¹ ≤ R
  change : ∀ g (f : Y → ℝ≥0∞), Measurable f →
    (∫⁻ y, ENNReal.ofReal (A g y).det * f (T g y) ∂μ) = ∫⁻ y, f y ∂μ
  tie : Y → G → G → Prop
  tie_meas : ∀ a b, MeasurableSet {y | tie y a b}
  tie_equiv : ∀ y, Equivalence (tie y)
  tie_left : ∀ y g a b, tie y (g*a) (g*b) ↔ tie y a b
  tie_shift : ∀ y g a b, tie (T g y) a b ↔ tie y (a*g) (b*g)
  tie_T : ∀ {y a b}, tie y a b → T a y = T b y
  tie_A : ∀ {y a b}, tie y a b → A a y = A b y
  b : Y → ℝ
  b_meas : Measurable b
  b_bounds : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ 0 < μ {y | c ≤ b y} ∧ ∀ y, |b y| ≤ C

attribute [instance] Dynamics.top Dynamics.t2 Dynamics.second Dynamics.meas Dynamics.borel Dynamics.fin

end HTPair
