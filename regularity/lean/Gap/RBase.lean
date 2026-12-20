import Gap.Targets

/-! The near-parabolic part of the arithmetic estimate, with fixed denominator.
No primitivity assumption is needed for this part. -/

noncomputable section
namespace Gap

namespace R

def DivBound (X : ℝ) : Prop :=
  ∀ z : ℤ, z ≠ 0 → |(z:ℝ)| ≤ X^1604 →
    ∃ T : Finset (ℤ × ℤ), (∀ a b : ℤ, a*b = z → (a,b) ∈ T) ∧ (T.card:ℝ) ≤ X^3

def Scalar (X N : ℝ) : Prop :=
  ∀ A : Mat ℝ, A.det = 1 → A.Bound X →
    |trc N A| ≤ X^403 ∧ (A.a ≠ A.d → |trc N A| ≤ X^205 / Real.sqrt |A.a - A.d|)

def Good (X : ℝ) (D : ℕ) (Z : Mat ℤ) : Prop :=
  Z.det = (D:ℤ)^2 ∧ (Z.normalize D).Bound X ∧ |(Z.normalize D).delta| < 1/X^240

end R

def NearSum (X : ℝ) : Prop :=
  ∀ (N : ℝ) (D : ℕ), 1 ≤ D → (D:ℝ) ≤ X^801 → R.Scalar X N →
    ∀ S : Finset (Mat ℤ), (∀ Z ∈ S, Z.det = (D:ℤ)^2 ∧ (Z.normalize D).Bound X ∧
       |(Z.normalize D).delta| < 1/X^240) →
       ∑ Z ∈ S, |trc N (Z.normalize D)| ≤ X^450 * D + (D:ℝ)^2/X^24

end Gap
