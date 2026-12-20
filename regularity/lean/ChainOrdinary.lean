import ChainScreen

/-! The full coordinate calculation, starting at an arbitrary smooth
Euclidean cycle. The indicated output is still a matrix filling. -/
noncomputable section
namespace HaefligerThurston.Localize
open Smooth Fourier Fourier.Tower Fourier.Tower.Round Wall
open Refinement Refinement.Tuples Finsupp Telescope
open scoped Diagram Classical RealInnerProductSpace
variable {ι I J : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {n m k p t a r : ℕ} {b : Bootstrap.Parameters} {Q : Plan ι b} {τ : Trace Q J} {ν : J}
    {D : Gate ι Q.d t} {V : Set (Space ι)}

open Filter AffinePlot AffinePlot.Stairs
variable {A : ℝ} {R : Gauge.Rates} {v : Pass.Solution (Prefix.Phase.standard ι)}
    {j : ℕ} {d : ℝ} {x : Chain (Space ι) (p+1)}

def ordinary (e : Light.Result v x A v.plan.d t j R d)
    (hd : v.plan.d=p+1) (u : actions ι v.plan.d ≤ t) :
    checks e.input.entry.trace () e.prepared.gate e.input.origin.x e.input.origin.m :=
  e.prepared.certificate.all e.bounds (e.original hd) u

def ResultAt (v : Pass.Solution (Prefix.Phase.standard ι)) (x : Chain (Space ι) (p+1))
    (A : ℝ) (t j : ℕ) (R : Gauge.Rates) (d : ℝ) :=
  ∃ e : Light.Result v x A v.plan.d t j R d,
    Nonempty (checks e.input.entry.trace () e.prepared.gate e.input.origin.x e.input.origin.m)

theorem all_coordinates (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] (p : ℕ)
    (h : p+1 ≤ Fintype.card ι) :
    ∃ (v : Pass.Solution (Prefix.Phase.standard ι)) (A : ℝ), v.plan.d=p+1 ∧
      ∀ x : Chain (Space ι) (p+1), differential p x = 0 →
      ∀ t, actions ι v.plan.d ≤ t → ∀ ε : ℝ, 0 < ε →
      ∃ R : Gauge.Rates, R.small ≤ ε ∧ ∀ d : ℝ, 0 < d → ∀ᶠ j in atTop, ResultAt v x A t j R d := by
  obtain ⟨v,W,hd,_,_,_,g⟩ := Light.universal ι p h
  refine ⟨v,W,hd,?_⟩
  intro x hx t ht ε hε
  obtain ⟨R,e,u⟩ := g x hx v.plan.d t ε hε
  refine ⟨R,e,fun d w => ?_⟩
  filter_upwards [u d w] with j y
  obtain ⟨f⟩ := y
  exact ⟨f,⟨ordinary f hd ht⟩⟩

end HaefligerThurston.Localize
