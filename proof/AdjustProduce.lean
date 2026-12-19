import AdjustOutput

/-! Produce the path input with the selected primitives and prices. -/
noncomputable section
namespace HaefligerThurston.Sheets.Adjust
open Smooth Fourier Fourier.Graph Fourier.Graph.Color AffinePlot
open Refinement Refinement.Tuples Localize
open scoped Diagram Classical
variable {ι I J X : Type} [Fintype ι] {n m j k r p t : ℕ}
    {A B : ℕ → ℝ} {d δ ε : ℝ}  {R : Gauge.Rates}
    open Fourier.Tower Filter
open scoped Topology
variable [DecidableEq ι] [Nonempty ι] {b₀ : Bootstrap.Parameters}
    {O : Round.Plan ι b₀} {τ : Trace O J} {ν : J}

variable {x : Normal (Actual ι)} {D : Gate ι O.d t}

namespace Case
variable (z : Case τ ν t R m x)
set_option maxHeartbeats 800000 in
theorem produce (h : 0<O.d) (e : stepCost ι O.d≤t)
    (a : ℕ) (v : (z.input h).Chosen a B) :
    Nonempty (Output τ ν t (increase R B) m a x) := by
  obtain ⟨Y,f,w,b⟩ := v
  change Change z.D Y (required ι O.d) B at f
  change Repair z.gauge z.flags (required ι O.d) a (bill τ ν m) Y w at b
  let d := b.result (z.prepared h) f e h
  let c := b.control (z.prepared h) f e h
  have l := b.launch (z.prepared h) f e h
  rw [z.rows] at l
  refine ⟨Y,f.rate.trans (by rw [z.rates]),fun i => (f.scale i).trans (by rw [z.scale]),
    d,c,z.flags,l,z.rows,?_,?_,z.visibility,z.marked,?_⟩
  · exact congrArg (focus ι) z.source.first
  · exact z.lifted.verified.full z.source.covers
  · exact fun i => z.inherited i.2

end Case
namespace Output
variable {a : ℕ} (v : Output τ ν t R m a x)

theorem positioned (L : Tower.Levels τ.family)
    (w : stepCost ι O.d + Paths.reserve O.d ≤ t)
    (h : O.d ≤ Fintype.card ι) :
    Nonempty (Paths.Launch.Output v.chart v.flags (stepCost ι O.d) m (price τ ν m a)
        w (levels τ L ν) h) :=
  v.launch.positioned w _ h

end Output
end HaefligerThurston.Sheets.Adjust
