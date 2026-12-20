import Family.CMat

noncomputable section
namespace HTFamily

def SphereBounds (d : ℕ) (C L : ℝ) : Prop :=
  ∀ A B : Matrix d, MatOK C A → MatOK C B → ∀ θ ψ : E d,
    ‖θ‖ = 1 → ‖ψ‖ = 1 →
      A.det ≤ L ∧
      |A.det - B.det| ≤ L * ‖A-B‖ ∧
      ‖dual (trans A θ)‖ ≤ L ∧
      ‖dual (trans A θ) - dual (trans B ψ)‖ ≤ L * (‖A-B‖ + ‖θ-ψ‖) ∧
      ‖power (dual (trans A θ))‖ ≤ L ∧
      ‖power (dual (trans A θ)) - power (dual (trans B ψ))‖ ≤
        L * (‖A-B‖ + ‖θ-ψ‖)

end HTFamily
