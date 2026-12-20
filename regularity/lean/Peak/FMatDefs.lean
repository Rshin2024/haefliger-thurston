import Peak.WBase
import Peak.CMat

/-! Shared bounds on determinants, their square roots, and tensor amplitudes. -/
noncomputable section
namespace Peak

structure MatCost (d : Shape) (C K : ℝ) : Prop where
  det : ∀ A : Matrix d, MatOK C A → A.det ≤ K
  root : ∀ A : Matrix d, MatOK C A → Real.sqrt A.det ≤ K
  rst : ∀ A B : Matrix d, MatOK C A → MatOK C B →
    |Real.sqrt A.det - Real.sqrt B.det| ≤ K * Real.sqrt ‖A-B‖
  amp : ∀ (A : Matrix d) (θ : E d), MatOK C A → ‖θ‖ = 1 → ‖ampT A θ‖ ≤ K
  acl : ∀ (A B : Matrix d) (θ : E d), MatOK C A → MatOK C B → ‖θ‖ = 1 →
    ‖ampT A θ - ampT B θ‖ ≤ K * ‖A-B‖

def MatCosts (d : Shape) : Prop :=
  ∀ C : ℝ, 1 ≤ C → ∃ K : ℝ, 1 ≤ K ∧ MatCost d C K

end Peak
