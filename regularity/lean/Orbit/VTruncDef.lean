import Orbit.VMatrixBase

/-! Finite-propagation truncations with common bounds on the operator norms. -/

noncomputable section
namespace HTOrbit.V
open Filter
open scoped Topology

variable {G J : Type} [Group G] [Countable G]

structure Trunc (s : Space G) (K : J → s.X → G → ℝ) (S : Set s.X)
    (E : J → Set s.X) where
  B : ℕ → ∀ (x : s.X), H (s.O x) →L[ℝ] H (J × s.O x)
  R : ℕ → ℝ
  ge : ∀ m, 1 ≤ R m
  norm : ∀ m x, ‖B m x‖ ≤ R m
  compat : ∀ m, Compatible s (B m)
  col : ∀ m x (b : s.O x), s.T b.val x ∉ S → B m x (δ b) = 0
  row : ∀ m x (w : H (s.O x)) j (a : s.O x), s.T a.val x ∉ E j → B m x w (j,a) = 0
  lim : ∀ x j (a b : s.O x), s.T a.val x ∈ E j → s.T b.val x ∈ S →
    Tendsto (fun m => entry (B m x) (j,a) b) atTop (𝓝 (K j (s.T a.val x) (b.val * a.val⁻¹)))
  abs : ∀ m x j (a b : s.O x),
    |entry (B m x) (j,a) b| ≤ |K j (s.T a.val x) (b.val * a.val⁻¹)|

end HTOrbit.V
