import Pair.WAnalytic
import Mathlib.Order.Filter.Ultrafilter.Basic

/-! Marked orbit laws, before restriction to a conull invariant set. -/
noncomputable section
namespace HTPair
open MeasureTheory Filter Metric
open scoped Topology ENNReal

structure Marked (d : Shape) (G : Type) [Group G] (a : G →* Maps d)
    (N : ℕ → ℕ) (gr : ∀ m, Grid d (N m)) (R : ℝ) where
  Y : Type
  [top : TopologicalSpace Y]
  [compact : CompactSpace Y]
  [t2 : T2Space Y]
  [second : SecondCountableTopology Y]
  [meas : MeasurableSpace Y]
  [borel : BorelSpace Y]
  μ : Measure Y
  [fin : IsFiniteMeasure μ]
  marks : ℕ → ℕ → HTPair.E d → Y
  T : G → Y → Y
  A : G → Y → Matrix d
  B : G → C(Y,ℝ)
  E : G → G → C(Y,ℝ)
  T_cont : ∀ g, Continuous (T g)
  T_one : ∀ y, T 1 y = y
  T_mul : ∀ g h y, T (g*h) y = T g (T h y)
  A_cont : ∀ g, Continuous (A g)
  T_marks : ∀ g m k x, T g (marks m k x) = marks m k (a g m x)
  A_marks : ∀ g m k x, A g (marks m k x) = fderiv ℝ (a g m : HTPair.E d → HTPair.E d) x
  B_marks : ∀ g m k x, B g (marks m k x) = (gr m).total (a g m x)
  E_marks : ∀ g h m k x, E g h (marks m k x) = near (N m) k (a g m x) (a h m x)
  B_bound : ∀ g y, |B g y| ≤ 1
  B_support : ∀ g m x, x ∉ closedBall (0:HTPair.E d) R → (gr m).total (a g m x) = 0
  B_shift : ∀ g h y, B g (T h y) = B (g*h) y
  E_shift : ∀ g h j y, E g h (T j y) = E (g*j) (h*j) y
  weak : ∀ W : C(Y,ℝ), Tendsto (fun m => avg fun k : Fin (N m) =>
    ∫ x in closedBall (0:HTPair.E d) R, W (marks m k.val x)) (hyperfilter ℕ).toFilter
    (𝓝 (∫ y, W y ∂μ))
  weak_prod : ∀ W : C(Y × Freq d,ℝ), Tendsto (fun m => avg fun k : Fin (N m) =>
    ∫ x in closedBall (0:HTPair.E d) R, ∫ q, W (marks m k.val x,q) ∂law d)
      (hyperfilter ℕ).toFilter (𝓝 (∫ y, W y ∂μ.prod (law d)))
  approx : ∀ W : C(Y × Freq d,ℝ),
    Approximable N gr (fun m k x q => W (marks m k x,q))
  mass : 0 < ∫ y, max 0 (2*B 1 y-1) * (B 1 y)^2 ∂μ
  A_pos : ∀ g, ∀ᵐ y ∂μ, 0 < (A g y).det
  A_mul : ∀ g h, ∀ᵐ y ∂μ, A (g*h) y = A g (T h y) * A h y
  A_one : ∀ᵐ y ∂μ, A 1 y = 1
  A_bound : ∀ g, ∃ C : ℝ, 0 < C ∧ ∀ᵐ y ∂μ,
    ‖A g y‖ ≤ C ∧ (A g y).det ≤ C ∧ (A g y).det⁻¹ ≤ C
  change : ∀ g (f : Y → ℝ≥0∞), Measurable f →
    (∫⁻ y, ENNReal.ofReal (A g y).det * f (T g y) ∂μ) = ∫⁻ y, f y ∂μ
  E_binary : ∀ g h, ∀ᵐ y ∂μ, E g h y = 0 ∨ E g h y = 1
  tie_equiv : ∀ᵐ y ∂μ, Equivalence (fun g h => E g h y = 1)
  tie_left : ∀ᵐ y ∂μ, ∀ g b c, E (g*b) (g*c) y = 1 ↔ E b c y = 1
  tie_T : ∀ᵐ y ∂μ, ∀ b c, E b c y = 1 → T b y = T c y
  tie_A : ∀ᵐ y ∂μ, ∀ b c, E b c y = 1 → A b y = A c y

attribute [instance] Marked.top Marked.compact Marked.t2 Marked.second Marked.meas
  Marked.borel Marked.fin

namespace Marked
variable {d : Shape} {G : Type} [Group G] {a : G →* Maps d}
  {N : ℕ → ℕ} {gr : ∀ m, Grid d (N m)} {R : ℝ}
  (M : Marked d G a N gr R)

def tie (y : M.Y) (b c : G) := M.E b c y = 1

theorem tie_meas (b c : G) : MeasurableSet {y | M.tie y b c} :=
  ((isClosed_singleton (x := (1 : ℝ))).preimage (M.E b c).continuous).measurableSet

theorem tie_shift (y : M.Y) (g b c : G) : M.tie (M.T g y) b c ↔ M.tie y (b*g) (c*g) := by
  simp only [tie, M.E_shift]

theorem tie_B : ∀ᵐ y ∂M.μ, ∀ b c, M.tie y b c → M.B b y = M.B c y := by
  filter_upwards [M.tie_T] with y hy
  intro b c h
  simpa only [M.B_shift, one_mul] using congrArg (M.B 1) (hy b c h)

end Marked
end HTPair
