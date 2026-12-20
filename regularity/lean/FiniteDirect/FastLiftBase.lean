import FiniteDirect.Order
import FiniteDirect.FastCover
import FiniteDirect.FramePatch

/-! Smooth approximation of the central parameter preserving the prescribed
zero coefficients on germs. -/
noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteOrderTools.FiniteGerms.Front
open scoped ContDiff Topology
open Hur.SphereGlue Filter

structure SmoothLift {n m i : ℕ} {d : FramedCover n m (Edge i)} (b : Buffer d) (ε : ℝ) where
  r : C(Edge i, Model n)
  inside : ∀ x, r x ∈ Fast.plane n i
  W : Edge i → Model n → Param n m
  smooth : ∀ x, ContDiff ℝ FiniteDirect.order (W x)
  agree : ∀ x, ∀ᶠ y in 𝓝 x, W x =ᶠ[𝓝 (r y)] W y
  permit : ∀ x, ∀ᶠ z in 𝓝 (r x), b.Permitted x (W x z)
  close : ∀ x, ‖W x (r x) - central d x‖ < ε

end FiniteOrderTools.FiniteGerms.Front
