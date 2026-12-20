import Gap.ABase
import Gap.WBase

/-! Finite approximations of a single low-frequency interval average. -/
noncomputable section
namespace Gap.Local
open MeasureTheory Filter
open scoped InnerProductSpace

abbrev K : Set ℝ := Set.Icc (-4) 3
def Inside (x : H) : Prop := ∀ᵐ t : ℝ, 3 < |t| → x t = 0
def SmallInput (f : ℝ → ℝ) : Prop := ∀ t, 3 < |t| → f t = 0

structure Cover (v : ℝ → H) (δ : ℝ) where
  J : Type
  [fin : Fintype J]
  u : J → ℝ
  w : J → ℝ → ℝ
  mem : ∀ j, u j ∈ K
  continuous : ∀ j, ContinuousOn (w j) K
  nonneg : ∀ j t, t ∈ K → 0 ≤ w j t
  unity : ∀ t ∈ K, ∑ j, w j t = 1
  close : ∀ j t, t ∈ K → w j t ≠ 0 → ‖v t - v (u j)‖ ≤ δ
attribute [instance] Cover.fin

structure Quad (v : ℝ → H) (ε : ℝ) where
  J : Type
  [fin : Fintype J]
  u : J → ℝ
  q : J → ℝ
  pos : ∀ j, 0 ≤ q j
  approx : ∀ x : H, |(∫ t in K, ⟪x,v t⟫_ℝ ^ 2) - ∑ j, q j * ⟪x,v (u j)⟫_ℝ ^ 2| ≤ ε * ‖x‖^2
attribute [instance] Quad.fin

structure Samples (N ε : ℝ) where
  J : Type
  [fin : Fintype J]
  u : J → ℝ
  q : J → ℝ
  pos : ∀ j, 0 ≤ q j
  approx : ∀ x : H, Inside x →
    |B N x x - ∑ j, q j * (mean N x (u j))^2| ≤ ε * ‖x‖^2
attribute [instance] Samples.fin

structure Acts (δ : ℝ) (T : Op) where
  I : Type
  [fin : Fintype I]
  [ne : Nonempty I]
  A : I → Mat ℝ
  det : ∀ i, (A i).det = 1
  near : ∀ i, (A i).Near δ
  contraction : ∀ x, ‖T x‖ ≤ ‖x‖
  value : ∀ x : H, ∀ f : ℝ → ℝ, ⇑x =ᵐ[volume] f →
    ⇑(T x) =ᵐ[volume] realAverage A f
attribute [instance] Acts.fin Acts.ne

end Gap.Local
