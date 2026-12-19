import GermFill
import GermBall
import SmoothConjecture

/-! Exact extension of classifying maps over the ordinary round disk. -/
noncomputable section
namespace HaefligerThurston.Extension
open scoped Topology unitInterval
open Hur
variable {k n : ℕ} {X : Type} [TopologicalSpace X] {x y : X}

open Geometric

abbrev Sphere (k : ℕ) := ↥(Metric.sphere (0 : Model (k+1)) 1)
abbrev Ball (k : ℕ) := ↥(Metric.closedBall (0 : Model (k+1)) 1)

theorem extend_sphere (hk : 0 < k) (h₀ : Subsingleton (π_ 0 X x))
    (hₖ : Subsingleton (π_ k X x)) (f : C(Sphere k,X)) :
    ∃ g : C(Ball k,X), ∀ z, g (sphereInclusion k z) = f z := by
  let a := f.comp ⟨sphereHomeo k,(sphereHomeo k).continuous⟩
  obtain ⟨b,hb⟩ := simplex_extension hk h₀ hₖ a
  refine ⟨b.comp ⟨(ballHomeo k).symm,(ballHomeo k).symm.continuous⟩,?_⟩
  intro z
  exact (hb ((sphereHomeo k).symm z)).trans
    (congrArg f ((sphereHomeo k).apply_symm_apply z))

end HaefligerThurston.Extension

namespace HaefligerThurston.LoopComparison
open scoped Topology
def Through {X : Type} [TopologicalSpace X] (x : X) (d : ℕ) :=
  ∀ k, k ≤ d → Subsingleton (π_ k X x)
end HaefligerThurston.LoopComparison
