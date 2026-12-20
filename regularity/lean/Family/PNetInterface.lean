import Family.WBase

/-! Internal nets for actors, first derivatives and a weight. -/
noncomputable section
namespace HTFamily
open Metric Filter

def probeClose {d : ℕ} {C : ℝ} (p q : ProbeCfg d C) (R : ℝ) (n : ℕ) : Prop :=
  ∀ x ∈ closedBall (0 : E d) R,
    dist (p.g x) (q.g x) ≤ (wh n ^ 12)⁻¹ ∧
    dist (p.h x) (q.h x) ≤ (wh n ^ 12)⁻¹ ∧
    ‖fderiv ℝ (p.g : E d → E d) x - fderiv ℝ (q.g : E d → E d) x‖ ≤ (wh n ^ 6)⁻¹ ∧
    ‖fderiv ℝ (p.h : E d → E d) x - fderiv ℝ (q.h : E d → E d) x‖ ≤ (wh n ^ 6)⁻¹ ∧
    |p.w x - q.w x| ≤ (wh n)⁻¹

def ProbeNet (d : ℕ) : Prop :=
  ∀ C R : ℝ, 1 ≤ C → 1 ≤ R →
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ n : ℕ in atTop,
      ∃ S : Finset (ProbeCfg d C),
        (S.card : ℝ) ≤ Real.exp (L * wh n ^ (12*d+1)) ∧
        ∀ p : ProbeCfg d C, ∃ q ∈ S, probeClose p q R n

end HTFamily
