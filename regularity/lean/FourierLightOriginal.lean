import FourierLightSource
/-!
# The primary-wall input for ordinary and simultaneous selected cycles
-/
noncomputable section
namespace HaefligerThurston.Fourier.Tower
open Filter Real Smooth AffinePlot.Sheets Prefix Prefix.Graded Prefix.Torus
open scoped Classical Topology ContDiff
variable {ι I J : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {t : Bootstrap.Parameters} {Q : Round.Plan ι t}
    {i r n k K : ℕ} {g : Lifts ι} {ε d : ℝ}

namespace Light
open AffinePlot AffinePlot.Stairs
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
variable {A W T : ℝ} {p m b N : ℕ}


variable {Z : Prefix.Phase.Frame ι} {v : Pass.Solution Z}
    {x : Chain (Space ι) (p+1)}


open Wall Wall.Tuples Wall.Tuples.Bridge Wall.Tuples.Paired Wall.Tuples.Tensor
open Coords
variable {G : Type} [Group G] {z y : Col I G}

open Graph Localize Prefix.Phase
open scoped Diagram
variable {τ : Trace Q J} {j : J} {D : Localize.Gate ι Q.d b}


def Input (D : Localize.Gate ι N b) (m : ℕ) (y : Normal (Actual ι)) :=
  Terms (D.good 0 0 (primaryWalls ι N) N) m
    (Diagram.orbit _ ((Diagram.Torus.style ι).lift y))

variable {R : Gauge.Rates} {w : Normal (Actual ι)} {l : ℕ→ℕ} {z : ℕ→Normal (Actual ι)}

lemma input (c : Certificate τ j D) (hd : 0<Q.d)
    (p : Supported w Q.d) (h : ∃ y, (τ.seed j).start=Seed.stage Q y m ∧
      classes (Seed.attach _ w)=classes y ∧ Terms (Seed.centered U Q.d) m y) :
    Input D m w := by
  obtain ⟨y,a,e,f⟩ := h
  exact source c hd p (by rw [a];rfl) e f

theorem Result.original {j : ℕ} (a : Result v x W v.plan.d b j R d)
    (hd : v.plan.d=p+1) :
    Input a.prepared.gate a.input.origin.m a.input.origin.x := by
  have u := a.input.origin.support
  rw [←hd] at u
  exact Light.input a.prepared.certificate (by omega) u a.input.entry.initial

theorem initial (e : Seed.Result v l z m) (j : ℕ)
    (hd : 0<v.plan.d) (p : Supported (z j) v.plan.d)
    (h : Prepared (e.input.entry j).trace R v.plan.d b) :
    Input h.gate m (z j) :=
  input (at_entry e j h) hd p (e.input.entry j).initial

theorem simultaneous (e : Seed.Result v l z m)
    (hd : 0<v.plan.d) (p : ∀ᶠ j in atTop, Supported (z j) v.plan.d)
    (b : ℕ) (he : 0<ε) :
    ∃ R : Gauge.Rates, R.small≤ε ∧ ∀ d : ℝ, 0<d → ∀ᶠ j in atTop,
      ∃ h : Prepared (e.input.entry j).trace R v.plan.d b,
        Nonempty (Certificate e.input.trace j h.gate) ∧ Input h.gate m (z j) ∧
        (∀ i, Gauge.shrink e.input.trace (j,i)≤d) ∧
        e.levels.ρ (Tower.start j)=l j ∧
        Diagram.BoundsInLimit (e.input.entry j).run (z j) := by
  obtain ⟨R,hR,f⟩ := series e v.plan.d b he
  refine ⟨R,hR,fun d h => ?_⟩
  filter_upwards [p,f d h] with j a t
  exact ⟨t.1,⟨at_entry e j t.1⟩,initial e j hd a t.1,t.2⟩

end Light

end HaefligerThurston.Fourier.Tower
