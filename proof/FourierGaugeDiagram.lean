import FourierTraceAxes
import TelescopeActual
/-!
# Smoothness, assigned symmetries and the actual telescoping equation on one system
-/
noncomputable section
namespace HaefligerThurston.Fourier.Gauge
open Rapid AffinePlot AffinePlot.Sheets Smooth Prefix Prefix.Torus Prefix.Phase
open scoped Topology ContDiff NNReal Classical

variable {ι X Y : Type} [Fintype ι] {n m k j r K : ℕ}
  {a b c d ε : ℝ} {A B : ℕ → ℝ} {g h f v : Lifts ι}
  {S : Set (Space ι)} {R T : Rates} {γ : Setup ι} {p q u v' : Actual ι}

open Tower
variable {J : Type} [DecidableEq ι] [Nonempty ι]
  {t : Bootstrap.Parameters} {Q : Round.Plan ι t}
  {z : Row J} {τ : Trace Q J}

open scoped Diagram
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples

structure Verified (τ : Trace Q J) : Prop where
  rows : ∀ q L i, i∈Diagram.labels (τ.frame q) L →
    ListBound τ q L (Diagram.labels (τ.frame q) L)
      ((Diagram.ladder (τ.path q.1)).matrix q.2 |>.row i)
  arrows : ∀ q L i, i∈Diagram.labels (τ.frame (Tower.succ q)) L →
    ListBound τ q L (Diagram.labels (τ.frame q) L)
      ((Diagram.ladder (τ.path q.1)).arrow q.2 |>.row i)
  cycles : ∀ q, ListBound τ q ∅ (Diagram.labels (τ.frame q) ∅)
      ((Diagram.records (τ.path q.1)).cycle q.2)
  links : ∀ q, ListBound τ q ∅ (Diagram.labels (τ.frame q) ∅)
      ((Diagram.records (τ.path q.1)).link q.2)

theorem verify (u : Charted τ (Diagram.diagramRate Q.p)) : Verified τ :=
  ⟨fun _ _ _ => row u,fun _ _ _ => arrow u,cycle u,link u⟩

theorem smooth_telescope (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (d : ℕ) (hd : 0<d) (h : d≤Fintype.card ι) :
    ∃ α : ℝ, 0<α ∧ ∀ W : ℝ, 0≤W →
      ∃ v : Pass.Solution (Prefix.Phase.standard ι), v.plan.d=d ∧ v.plan.α=α ∧
      v.plan.W₀=W+1 ∧
      ∀ᶠ T : ℝ in Filter.atTop, ∀ (cap m : ℕ), v.parameters.r₀ ≤ cap → (m:ℝ)≤Real.exp (W*T) →
      ∀ x : Normal (Actual ι),
      Terms (Seed.simplex (Seed.source ι α T v.parameters.r₀) d) m x →
      (Refinement.Tuples.translations _).q (Tuples.d _ x)=0 →
      ∃ u : Seed.Launch v T cap m x, Diagram.BoundsInLimit u.run x ∧ Verified u.trace := by
  obtain ⟨α,e,h⟩ := Seed.smooth_tower ι d hd h
  refine ⟨α,e,fun W a => ?_⟩
  obtain ⟨v,p,q,r,h⟩ := h W a
  refine ⟨v,p,q,r,?_⟩
  filter_upwards [h] with T h
  intro cap m b c x y z
  obtain ⟨u,g⟩ := h _ _ b c _ y z
  exact ⟨u,Diagram.telescope u,verify g⟩

end HaefligerThurston.Fourier.Gauge
