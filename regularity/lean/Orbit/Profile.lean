import Orbit.AFlatDefs

/-! # Measurable data for the top-dimensional determinant pairing

The group maps a source y to T g y. Its Jacobian is the determinant of
A g y. The equivalence relation identifies indistinguishable labels.
The interpretation of V g i y a is a column of the projected logarithmic
derivative, with the original tensor coordinates retained. -/
noncomputable section
namespace HTOrbit
open MeasureTheory
open scoped ENNReal

variable {d : Shape}

def pull (A : Matrix d) (V : Tensor d) : Tensor d :=
  fun i => ∑ j : Ind d, (∏ l : Fin d.d, (A (basis (i l))) (j l)) * V j

def axis (i : Fin d.p) : Tensor d := power (basis i)

structure Profile (d : Shape) (G : Type) [Group G] (F : Fin d.p → G)
    (flatG : G → Prop) where
  Y : Type
  [meas : MeasurableSpace Y]
  μ : Measure Y
  [fin : IsFiniteMeasure μ]
  T : G → Y → Y
  T_one : ∀ y, T 1 y = y
  T_mul : ∀ g h y, T (g*h) y = T g (T h y)
  T_meas : ∀ g, Measurable (T g)
  A : G → Y → Matrix d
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
  V : G → Fin d.p → Y → G → Tensor d
  V_meas : ∀ g i a j, Measurable (fun y => V g i y a j)
  V_tie : ∀ g i {y a b}, tie y a b → V g i y a = V g i y b
  V_mul : ∀ g h i y a, V (g*h) i y a =
    V h i y a + pull (A h y) (V g i (T h y) (a*h⁻¹))
  V_flat : ∀ g, flatG g → ∀ i y a, V g i y a = 0
  energy : ∀ g i j, ∃ w : Y → ℝ, Integrable w μ ∧ ∀ y (S : Finset G),
    (∀ a ∈ S, ∀ b ∈ S, tie y a b → a = b) →
      (∑ a ∈ S, (V g i y a j)^2) ≤ w y
  b : Y → ℝ
  b_meas : Measurable b
  b_bounds : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ 0 < μ {y | c ≤ b y} ∧ ∀ y, |b y| ≤ C
  hit : ∀ i j y a, i = j → tie y a 1 → V (F i) j y a = b y • axis i
  miss : ∀ i j y a, ¬ (i = j ∧ tie y a 1) → V (F i) j y a = 0

attribute [instance] Profile.meas Profile.fin

end HTOrbit
