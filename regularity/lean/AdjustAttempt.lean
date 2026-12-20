import AdjustProduce

/-! A cofinal sequence of attempts for the very same smooth cycle.
All have the same frequency and derivative constants. -/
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

open AffinePlot.Stairs
variable {W₀ : ℝ} {x₀ : AffinePlot.Chain (Space ι) (p+1)}
    {v : Pass.Solution (Prefix.Phase.standard ι)}


structure Attempt (v : Pass.Solution (Prefix.Phase.standard ι))
    (x₀ : AffinePlot.Chain (Space ι) (p+1)) (W₀ : ℝ) (t : ℕ) (R : Gauge.Rates)
    (d : ℝ) where
  time : ℕ
  e : Light.Result v x₀ W₀ v.plan.d t time R d
  caseAt : Case e.input.entry.trace () t R e.input.origin.m e.input.origin.x

theorem make (a : Light.Result v x₀ W₀ v.plan.d t j R d) (hd : v.plan.d=p+1)
    (ht : stepCost ι v.plan.d≤t) :
    Nonempty (Attempt v x₀ W₀ t R d) := by
  have w : 0<v.plan.d := by omega
  have hy : required ι v.plan.d ≤ t := (Nat.le_add_right _ _).trans ht
  obtain ⟨y⟩ := Case.build a.prepared.certificate a.bounds (a.resident hd) w hy rfl
    (fun _ => rfl)
  exact ⟨j,a,y⟩

def sequence (n : ℕ) := (1:ℝ)/(n+1:ℝ)
lemma sequence_pos (n : ℕ) : 0<sequence n := by unfold sequence;positivity
lemma sequence_zero : Tendsto sequence atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

namespace Attempt
variable (a : Attempt v x₀ W₀ t R d)

def input (h : 0<v.plan.d) := a.caseAt.input h

lemma height (h : 0<v.plan.d) : (a.input h).height ≤ d := by
  change a.caseAt.D.scale 0 ≤ d
  rw [a.caseAt.scale];exact a.e.small _

lemma tends (h : 0<v.plan.d) (u : ∀ i, Attempt v x₀ W₀ t R (sequence i)) :
    Tendsto (fun i => ((u i).input h).height) atTop (𝓝 0) :=
  squeeze_zero (fun i => ((u i).input h).gate.pos _) (fun i => (u i).height h) sequence_zero

end Attempt
end HaefligerThurston.Sheets.Adjust
