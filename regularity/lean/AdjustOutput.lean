import AdjustConstruct

/-! Complete data passed to the geometric bar construction. Each
column retains its original stage and every required exterior index. -/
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

def rowPrice (τ : Trace O J) (ν : J) (n : ℕ) :=
  O.d+2+rowCost O.d (totalPrice τ ν) (Fintype.card ι) n

def price (τ : Trace O J) (ν : J) (m a : ℕ) :=
  cost O.d a (rowPrice τ ν) (Case.bill τ ν m)

structure Output (τ : Trace O J) (ν : J) (t : ℕ) (R : Gauge.Rates)
    (m a : ℕ) (x : Normal (Actual ι)) where
  gate : Gate ι O.d t
  rates : gate.rates = R
  scale : ∀ j, gate.scale j = root (Gauge.shrink τ (ν,j))
  matrix : DiagramFilling (Sheets.W ι) O.d
  chart : Control gate matrix
  flags : matrix.Index → List ι
  launch : Paths.Launch chart flags (stepCost ι O.d) m (price τ ν m a)
  rows : chart.price = rowPrice τ ν
  value : matrix.value = focus ι (Diagram.orbit _ ((Diagram.Torus.style ι).lift x))
  covers : chart.covers Set.univ
  visible : ∀ i, matrix.keep i ↔ flags i=[]
  reserve : ∀ i j, j∈flags i → j∈(chart.label i).reserved
  inherited : ∀ i, ComesFrom τ ν (matrix.stage i) (chart.label i)

namespace Case
variable (z : Case τ ν t R m x)

def input (h : 0<O.d) : Input ι O.d t (required ι O.d) R where
  gate := z.D
  diagram := z.system
  chart := z.gauge
  J := z.flags
  width := bill τ ν m
  count := m
  proof := z.prepared h
  rates := z.rates
  pos j := by rw [z.scale];exact Gauge.shrink_pos ..
  small := by rw [funext z.scale];exact decay _ _

lemma rows : z.gauge.price = rowPrice τ ν := by
  change (fun n => O.d+2+z.source.data.price n) = _
  rw [z.source.rows]
  rfl

lemma visibility (i : z.system.Index) : z.system.keep i ↔ z.flags i=[] :=
  ⟨fun h => h.1,fun h => ⟨h,z.keep _⟩⟩

lemma marked (i : z.system.Index) (j : ι) (e : j ∈ z.flags i) :
    j ∈ (z.gauge.label i).reserved :=
  Finset.mem_union_right _ (List.mem_toFinset.mpr e)

end Case
end HaefligerThurston.Sheets.Adjust
