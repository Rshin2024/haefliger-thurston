import SheetPrice
import FourierLightScreen

/-! Combining all cut lists and all sheets with the actual affine
cycle produced by the smooth startup. -/
noncomputable section
namespace HaefligerThurston.Sheets
open Localize
open Smooth Fourier Fourier.Tower Fourier.Tower.Round Wall
open Refinement Refinement.Tuples Finsupp Telescope
open scoped Diagram Classical RealInnerProductSpace
variable {ι I J : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {n m k p t a r : ℕ} {b : Bootstrap.Parameters} {Q : Plan ι b} {τ : Trace Q J} {ν : J}
    {D : Gate ι Q.d t} {V : Set (Space ι)}

variable {m₀ : ℕ} {F G : ℕ → ℕ} {p₀ : ℕ} {D₀ : Gate ι p₀ t}
    {x : Normal (Actual ι)}

def required (ι : Type) [Fintype ι] (p : ℕ) := finishAt p (actions ι p)

lemma enough (ι : Type) [Fintype ι] (p : ℕ) : actions ι p ≤ required ι p := by
  unfold required finishAt;omega

structure Decorated (d : Screen D₀ x m₀ F G) where
  data : ℕ → Cut.Col ι d.matrix.Index (Bundle ι)
  verified : Result d.data (required ι p₀)
    (finalPrice ι p₀ (actions ι p₀) m₀ F G) data

theorem built (d : Screen D₀ x m₀ F G) (h : Light.ExactInput D₀ m₀ x)
    (v : 0<p₀) (e : required ι p₀ ≤ t) : Nonempty (Decorated d) := by
  have a : Terms (Light.occupant D₀) m₀ d.matrix.value := by rw [d.first]; exact h
  obtain ⟨u,b⟩ := resolve d.test a v e
  rw [d.rows] at b
  exact ⟨u,b⟩

def furnished (τ : Trace Q J) (ν : J) (D : Gate ι Q.d t)
    (x : Normal (Actual ι)) (m : ℕ) :=
  ∃ d : checks τ ν D x m, Light.ExactInput D m x ∧ Graph.Color.Safe D ∧
    Nonempty (Decorated d)

theorem available (h : 0<Q.d) (u : required ι Q.d ≤ t)
    (a : Nonempty (checks τ ν D x m)) (b : Light.ExactInput D m x)
    (c : Graph.Color.Safe D) : furnished τ ν D x m := by
  obtain ⟨d⟩ := a
  exact ⟨d,b,c,built d b h u⟩

end HaefligerThurston.Sheets
