import Gap.GBase

/-! Integrated test moments and the scalar operator estimate. -/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Gap

/-- The Haar trace at resolution N of a power of the symmetric operator. -/
def ATrace (T : Op) (N : ℝ) (j : ℕ) : ℝ :=
  N * ∫ u, cut u * ⟪(T^j) (haarℓ N u), haarℓ N u⟫_ℝ

/-- A weighted trace bound on every finite interval of sufficiently high resolutions. -/
def ATraceBound (T : Op) (c : ℝ) : Prop :=
  ∃ j₀ : ℕ, ∀ J : ℕ, j₀ ≤ J → ∃ k : ℕ → ℕ,
    (∀ i ∈ Finset.Ico j₀ J, 0 < k i) ∧
    (∑ i ∈ Finset.Ico j₀ J, c^(2*k i) * ATrace T ((2:ℝ)^i) (2*k i)) ≤ 1

def AHigh (a b : ℕ) (x y : H) : ℝ :=
  ∑ i ∈ Finset.Ico a b, C ((2:ℝ)^i) x y

def ARest (b : ℕ) (x y : H) : ℝ :=
  ⟪x,y⟫_ℝ - B ((2:ℝ)^b) x y

/-- Operator estimate supplied by the two-power argument. -/
def AConclusion (T : Op) (c : ℝ) : Prop :=
  ∃ j₀ : ℕ, ∀ x : H, (∀ᵐ t : ℝ, 3 < |t| → x t = 0) →
    ‖T x‖ ≤ 2 / c * ‖x‖ + Real.sqrt (B ((2:ℝ)^j₀) x x)

end Gap
