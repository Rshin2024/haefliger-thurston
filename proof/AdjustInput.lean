import AdjustOne

/-! A batch of matrix diagrams may have widely different widths.
Projection and the choice of high norms use only the common rates and
the convergence of the coarse variation scales. -/
noncomputable section
namespace HaefligerThurston.Sheets.Adjust
open Smooth Fourier Fourier.Graph Fourier.Graph.Color AffinePlot
open Refinement Refinement.Tuples Localize
open scoped Diagram Classical
variable {ι I J X : Type} [Fintype ι] {n m j k r p t : ℕ}
    {A B : ℕ → ℝ} {d δ ε : ℝ} {D D' : Gate ι p t} {R : Gauge.Rates}
    {S : Set (Space ι)} {g : Point n → AffinePlot.Sheets.Lifts ι}
    {F : Gauge.Plots ι X} {v : Fin (n+1) → X} {l : List ι}
    {y : Bundle ι}
open Wall Paths Finsupp
variable {Q : DiagramFilling (Sheets.W ι) p}
    {C : Localize.Control D Q} {J₀ : Q.Index → List ι}
    {f : ℕ → ℕ} {b a : ℕ} {i : Q.Index}


open Filter
open scoped Topology
structure Input (ι : Type) [Fintype ι] (p t k : ℕ) (R : Gauge.Rates) where
  gate : Gate ι p t
  diagram : DiagramFilling (Sheets.W ι) p
  chart : Localize.Control gate diagram
  J : diagram.Index → List ι
  width : ℕ → ℕ
  count : ℕ
  proof : Before chart J k count width
  rates : gate.rates = R
  pos : ∀ j, 0 < gate.scale j
  small : Tendsto gate.scale atTop (𝓝 0)

namespace Input
variable (a : Input ι p t k R)

def height := a.gate.scale 0
def admits (m : ℕ) (B : ℕ→ℝ) := allowance a.chart a.J k m a.width B

def Chosen (m : ℕ) (B : ℕ→ℝ) :=
  ∃ D' : Gate ι p t, Change a.gate D' k B ∧
    ∃ w, Repair a.chart a.J k m a.width D' w

theorem materialize (h : a.admits m B) (e : envelope ι R p k ≤ B)
    (b : ReadyAt ι (increase R B) p t (root a.height)) :
    a.Chosen m B := by
  let D' : Gate ι p t :=
    { rates := increase R B
      tight := (show (increase R B).small = a.gate.rates.small by rw [a.rates];rfl).le.trans
        a.gate.tight
      scale := fun j => root (a.gate.scale j)
      pos := fun j => root_nn (a.gate.pos j)
      anti := fun _ _ t => root_mono (a.gate.pos _) (a.gate.anti t)
      small := b }
  have x : Change a.gate D' k B := by
    refine ⟨?_,fun _ => rfl,?_⟩
    · rw [a.rates]
    · rw [Gate.high,a.rates];exact e
  exact ⟨D',x,apply_all h x⟩

end Input
end HaefligerThurston.Sheets.Adjust
