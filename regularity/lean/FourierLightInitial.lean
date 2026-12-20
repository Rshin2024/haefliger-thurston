import FourierLightOriginal
import ChainBaseChains
/-!
# Exact initial Pass for the uncolored cut resolution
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

variable {R : Gauge.Rates} {w : Normal (Actual ι)} {l : ℕ→ℕ} {z : ℕ→Normal (Actual ι)}

theorem Result.starts {j : ℕ} (a : Result v x W v.plan.d b j R d)
    (hd : v.plan.d=p+1) :
    (a.prepared.certificate.control a.bounds).Pass 0 a.input.origin.m
      (Localize.totalPrice a.input.entry.trace ()) :=
  a.prepared.certificate.start a.bounds _ (a.original hd)

theorem series_start (e : Seed.Result v l z m) (j : ℕ)
    (hd : 0<v.plan.d) (p : Supported (z j) v.plan.d)
    (h : Prepared (e.input.entry j).trace R v.plan.d b) :
    ((at_entry e j h).control (e.bounds j)).Pass 0 m
      (Localize.totalPrice e.input.trace j) :=
  (at_entry e j h).start (e.bounds j) _ (initial e j hd p h)

theorem simultaneous_start (e : Seed.Result v l z m)
    (hd : 0<v.plan.d) (p : ∀ᶠ j in atTop, Supported (z j) v.plan.d)
    (b : ℕ) (he : 0<ε) :
    ∃ R : Gauge.Rates, R.small≤ε ∧ ∀ d : ℝ, 0<d → ∀ᶠ j in atTop,
      ∃ h : Prepared (e.input.entry j).trace R v.plan.d b,
        ((at_entry e j h).control (e.bounds j)).Pass 0 m (Localize.totalPrice e.input.trace j) ∧
        (∀ i, Gauge.shrink e.input.trace (j,i)≤d) ∧ e.levels.ρ (Tower.start j)=l j := by
  obtain ⟨R,hR,f⟩ := series e v.plan.d b he
  refine ⟨R,hR,fun d h => ?_⟩
  filter_upwards [p,f d h] with j a t
  exact ⟨t.1,series_start e j hd a t.1,t.2.1,t.2.2.1⟩

end Light

end HaefligerThurston.Fourier.Tower
