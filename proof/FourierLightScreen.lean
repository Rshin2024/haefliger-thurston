import FourierLightThin
import FourierGraphColorMotion
/-!
# Actual screen, all coefficient estimates and Euclidean sheet allowance on a single choice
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

open Localize
variable {R : Gauge.Rates} {τ : Trace Q Unit}

lemma Prepared.safe (h : Prepared τ R N b)
    (he : Gauge.shrink τ ((),0) ≤ Graph.Color.allowance ι R N b) : Graph.Color.Safe h.gate :=
  Graph.Color.safe he

theorem ordinary_screen (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] (p : ℕ)
    (h : p+1 ≤ Fintype.card ι) :
    ∃ (v : Pass.Solution (Prefix.Phase.standard ι)) (A : ℝ), v.plan.d=p+1 ∧
      ∀ x : Chain (Space ι) (p+1), differential p x = 0 →
      ∀ b, actions ι v.plan.d ≤ b → ∀ ε : ℝ, 0 < ε →
      ∃ R : Gauge.Rates, R.small ≤ ε ∧ ∀ d : ℝ, 0 < d → ∀ᶠ j in atTop,
        ∃ e : Result v x A v.plan.d b j R d,
          Nonempty (checks e.input.entry.trace () e.prepared.gate e.input.origin.x e.input.origin.m) ∧
          ExactInput e.prepared.gate e.input.origin.m e.input.origin.x ∧
          Graph.Color.Safe e.prepared.gate := by
  obtain ⟨v,A,hd,_,_,_,g⟩ := universal ι p h
  refine ⟨v,A,hd,fun x hx b hb ε he => ?_⟩
  obtain ⟨R,hR,f⟩ := g x hx v.plan.d b ε he
  refine ⟨R,hR,fun d hu => ?_⟩
  filter_upwards [f _ (lt_min hu (Graph.Color.allowance_pos ι R v.plan.d b))] with j e
  obtain ⟨a⟩ := e
  let c : Result v x A v.plan.d b j R d :=
    { a with small := fun q => (a.small q).trans (min_le_left ..) }
  exact ⟨c,⟨Localize.ordinary c hd hb⟩,c.resident hd,
    c.prepared.safe ((a.small _).trans (min_le_right ..))⟩

open ThinArray
variable {D B : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  {α β γ : Weight ℕ}

namespace Samples
variable {s : Placement.Linear.Initial.Stage α β γ} {x : ThinArray.Chains γ D B n}

theorem Placement.safe_screen (a : Placement ι s.level (expansion γ) (ThinArray.read n x) n)
    (hn : 0<n) (hd : n≤Fintype.card ι) :
    ∃ (q : Pass.Solution (Prefix.Phase.standard ι)) (k : ℕ)
      (w : Seed.Result q (Seed.tail (Seed.tail s.level a.r) k) (Seed.tail (Light.original a.rows) k) a.m),
      q.plan.d=n ∧ quantitative w.input.trace w.levels a.m ∧
      ∀ b, actions ι n≤b → ∀ ε : ℝ, 0<ε →
      ∃ R : Gauge.Rates, R.small≤ε ∧ ∀ d : ℝ, 0<d → ∀ᶠ j in atTop,
      ∃ h : Prepared (w.input.entry j).trace R q.plan.d b,
        Nonempty (checks w.input.trace j h.gate (Light.original a.rows (j+k)) a.m) ∧
        ExactInput h.gate a.m (Light.original a.rows (j+k)) ∧
        Graph.Color.Safe h.gate ∧ (∀ i, Gauge.shrink w.input.trace (j,i)≤d) ∧
        w.levels.ρ (Tower.start j)=s.level (j+k+a.r) ∧
        AffinePlot.Stairs.send (undo (inclusion ι)) (Tail.Bar.proj _ (Light.original a.rows (j+k))) =
          Tail.Bar.push (chart a.e γ (j+k+a.r)) (Tail.Bar.proj _ (raw x (j+k+a.r))) := by
  obtain ⟨q,k,w,t,y,f⟩ := a.screen hn hd
  refine ⟨q,k,w,t,y,fun b hb ε he => ?_⟩
  obtain ⟨R,hR,g⟩ := f b hb ε he
  refine ⟨R,hR,fun d hu => ?_⟩
  filter_upwards [g _ (lt_min hu (Graph.Color.allowance_pos ι R q.plan.d b))] with j e
  obtain ⟨h,c,u,l,r,s⟩ := e
  exact ⟨h,c,u,h.safe ((l 0).trans (min_le_right ..)),fun i => (l i).trans (min_le_left ..),r,s⟩

end Samples
end Light

end HaefligerThurston.Fourier.Tower
