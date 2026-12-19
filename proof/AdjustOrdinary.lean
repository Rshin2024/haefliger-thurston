import AdjustAttempt

/-! Full ordinary startup through the height reduction. A single
choice of rates supplies arbitrarily small initial variation. -/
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


structure Witness (v : Pass.Solution (Prefix.Phase.standard ι))
    (x₀ : AffinePlot.Chain (Space ι) (p+1)) (W₀ : ℝ) (t : ℕ) (R : Gauge.Rates)
    (M : ℕ) (δ : ℝ) where
  old : Gauge.Rates
  d : ℝ
  sample : Attempt v x₀ W₀ t old d
  ready : Output sample.e.input.entry.trace () t R sample.e.input.origin.m M sample.e.input.origin.x
  small : ready.gate.scale 0 ≤ δ

theorem single (v : Pass.Solution (Prefix.Phase.standard ι)) {A : ℝ}
    (h : 0<v.plan.d) (ht : stepCost ι v.plan.d≤t)
    (u : ∀ i, Attempt v x₀ A t R (sequence i)) :
    ∃ (R' : Gauge.Rates) (M : ℕ), R'.small = R.small ∧
      ∀ δ : ℝ, 0<δ → Nonempty (Witness v x₀ A t R' M δ) := by
  obtain ⟨P⟩ := Triangle.choose ι v.plan.d t (required ι v.plan.d) R
  have ht' : required ι v.plan.d < t := by unfold stepCost at ht;omega
  obtain ⟨B,_,w⟩ := batch P ht' (Attempt.tends h u)
  refine ⟨increase R B,P.M,rfl,?_⟩
  intro δ hd
  have r := (tends.comp sequence_zero).eventually_le_const hd
  obtain ⟨i,a,g⟩ := (w.and r).exists
  obtain ⟨Y⟩ := (u i).caseAt.produce h ht _ a
  refine ⟨R,sequence i,u i,Y,?_⟩
  rw [Y.scale]
  exact (root_mono (Gauge.shrink_pos _ _).le ((u i).e.small _)).trans g

theorem ordinary (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] (p : ℕ)
    (h : p+1≤Fintype.card ι) :
    ∃ (v : Pass.Solution (Prefix.Phase.standard ι)) (A : ℝ), v.plan.d=p+1 ∧
      ∀ x : AffinePlot.Chain (Space ι) (p+1), differential p x = 0 →
      ∀ t, stepCost ι v.plan.d ≤ t → ∀ ε : ℝ, 0 < ε →
      ∃ (R : Gauge.Rates) (M : ℕ), R.small ≤ ε ∧
        ∀ δ : ℝ, 0 < δ → Nonempty (Witness v x A t R M δ) := by
  obtain ⟨v,A,hd,_,_,_,g⟩ := Light.universal ι p h
  refine ⟨v,A,hd,?_⟩
  intro x hx t ht ε he
  obtain ⟨R,hR,u⟩ := g x hx v.plan.d t ε he
  have a (i : ℕ) : Nonempty (Attempt v x A t R (sequence i)) := by
    obtain ⟨j,⟨w⟩⟩ := (u _ (sequence_pos i)).exists
    exact make w hd ht
  obtain ⟨R',M,e,w⟩ := single v (x₀:=x) (A:=A) (R:=R) (by omega) ht
    (fun i => Classical.choice (a i))
  exact ⟨R',M,e.trans_le hR,w⟩

end HaefligerThurston.Sheets.Adjust
