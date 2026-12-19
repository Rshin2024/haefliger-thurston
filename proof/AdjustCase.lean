import AdjustFamily
import PathsLaunchResult

/-! An input with its external sheet indices, access to the prescribed
geometry, and the unchanged integer levels. -/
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

open Fourier.Tower Filter
open scoped Topology
variable [DecidableEq ι] [Nonempty ι] {b₀ : Bootstrap.Parameters}
    {O : Round.Plan ι b₀} {τ : Trace O J} {ν : J}

def levels (τ : Trace O J) (L : Tower.Levels τ.family) (j : J) : Paths.Schedule where
  rho i := L.ρ (j,i)
  positive i := L.pos (j,i)
  grows := fun _ _ e => Nat.cast_le.mp (L.monotone (Tower.growth O) j e)

lemma decay (τ : Trace O J) (j : J) :
    Tendsto (fun n => Gauge.shrink τ (j,n)) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => (j,n)) atTop cofinite := by
    rw [← Nat.cofinite_eq_atTop]
    exact Function.Injective.tendsto_cofinite (fun _ _ a => (Prod.mk.inj a).2)
  have z := (τ.family.diverge.comp h).const_mul_atTop (by norm_num : (0:ℝ)<1/10)
  simpa only [Gauge.shrink,Function.comp_def,neg_mul] using Real.tendsto_exp_neg_atTop_nhds_zero.comp z

def ComesFrom (τ : Trace O J) (ν : J) (n : ℕ) (a : Localize.Label ι O.d) :=
  (∃ i, a.axes = (τ.frame (ν,n)).axes i) ∨
    (∃ i, a.axes = (τ.frame (ν,n+1)).axes i)

structure Case (τ : Trace O J) (ν : J) (t : ℕ) (R : Gauge.Rates) (m : ℕ)
    (x : Normal (Actual ι)) where
  D : Gate ι O.d t
  rates : D.rates=R
  scale : ∀ j, D.scale j = Gauge.shrink τ (ν,j)
  source : checks τ ν D x m
  keep : ∀ i, source.matrix.keep i
  inherited : ∀ i, ComesFrom τ ν (source.matrix.stage i) (source.data.label i)
  compact : Tower.Light.ExactInput D m x
  lifted : Decorated source

namespace Case
variable {x : Normal (Actual ι)} (z : Case τ ν t R m x)

def system := z.lifted.verified.diagram
def gauge : Localize.Control z.D z.system := z.lifted.verified.control
def flags (i : z.system.Index) := i.1

def bill (τ : Trace O J) (ν : J) (m : ℕ) :=
  finalPrice ι O.d (actions ι O.d) m
    (rowCost O.d (totalPrice τ ν) (Fintype.card ι))
    (width O.d m (totalPrice τ ν) (Fintype.card ι))

lemma prepared (h : 0<O.d) :
    Before z.gauge z.flags (required ι O.d) m (bill τ ν m) :=
  before z.lifted.verified h z.source.test.clean
    (by rw [z.source.first];exact z.compact)

end Case
end HaefligerThurston.Sheets.Adjust
