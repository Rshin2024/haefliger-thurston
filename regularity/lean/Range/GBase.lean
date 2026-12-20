import Range.Base
import Mathlib.Analysis.Convex.Segment

/-! # Compact arrangements and spatial chart families -/
noncomputable section
namespace HTRange
open FiniteTransport Critical.Component Metric

variable {n r : ℕ} {T : Type} [TopologicalSpace T] {K : Set (E n)}

/-- A ball may cover a large isolated slot. Each point then lies close
to the part of the slot visible from a common point. -/
def Cover (K : Set (E n)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (m : ℕ) (c : Fin m → E n) (R : Fin m → ℝ),
    (∀ i, 0 < R i) ∧
    (Pairwise fun i j => Disjoint (closedBall (c i) (R i)) (closedBall (c j) (R j))) ∧
    (K ⊆ ⋃ i, ball (c i) (R i)) ∧
    ∀ i, ∃ a ∈ K, ∀ x ∈ closedBall (c i) (R i), ∃ b ∈ K,
      dist x b < ε ∧ segment ℝ a b ⊆ K

/-- Spatial representatives have global jets and are regular on the specified set. -/
structure ChartOn (r : ℕ) (T : Type) [TopologicalSpace T] (K : Set (E n)) where
  f : T → E n → E n
  jets : Jets r f
  inj : ∀ t, Set.InjOn (f t) K
  reg : ∀ t x, x ∈ K → IsUnit (fderiv ℝ (f t) x)

/-- The chart changes are scalar and have constant derivative along straight pieces. -/
structure Straight (F : ChartOn r T K) : Prop where
  scalar : ∀ t x, x ∈ K → ∃ a : ℝ, 0 < a ∧
      fderiv ℝ (F.f t) x = a • ContinuousLinearMap.id ℝ (E n)
  flat : ∀ t x y, segment ℝ x y ⊆ K →
      fderiv ℝ (F.f t) y = fderiv ℝ (F.f t) x

end HTRange
