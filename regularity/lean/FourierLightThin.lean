import FourierLightRecover
/-!
# Simultaneous cut screens for actual expanded thin cycles, with the exact original value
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

open Tail.Bar
variable {G H : Type} [Group G] [Group H] {l : ℕ→ℕ}

namespace Samples
variable {P : Finset G} {u : ℕ→G→H}

variable {a : ℕ→G→Pieces ι}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {F : ℕ→G→Rapid.Diff E} {e : E ≃L[ℝ] Space ι}

open ThinArray
variable {D B : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  {α β γ : Weight ℕ}

open Localize
variable {s : Placement.Linear.Initial.Stage α β γ} {x : ThinArray.Chains γ D B n}

theorem Placement.screen (a : Placement ι s.level (expansion γ) (ThinArray.read n x) n)
    (hn : 0<n) (hd : n≤Fintype.card ι) :
    ∃ (q : Pass.Solution (Prefix.Phase.standard ι)) (k : ℕ)
      (w : Seed.Result q (Seed.tail (Seed.tail s.level a.r) k) (Seed.tail (Light.original a.rows) k) a.m),
      q.plan.d=n ∧ quantitative w.input.trace w.levels a.m ∧
      ∀ b, actions ι n≤b → ∀ ε : ℝ, 0<ε →
      ∃ R : Gauge.Rates, R.small≤ε ∧ ∀ d : ℝ, 0<d → ∀ᶠ j in atTop,
      ∃ h : Prepared (w.input.entry j).trace R q.plan.d b,
        Nonempty (checks w.input.trace j h.gate (Light.original a.rows (j+k)) a.m) ∧
        ExactInput h.gate a.m (Light.original a.rows (j+k)) ∧
        (∀ i, Gauge.shrink w.input.trace (j,i)≤d) ∧ w.levels.ρ (Tower.start j)=s.level (j+k+a.r) ∧
        AffinePlot.Stairs.send (undo (inclusion ι)) (proj _ (Light.original a.rows (j+k))) =
          Tail.Bar.push (chart a.e γ (j+k+a.r)) (proj _ (raw x (j+k+a.r))) := by
  obtain ⟨q,k,w,t,y,f⟩ := a.output hn hd
  refine ⟨q,k,w,t,y,fun b hb ε he => ?_⟩
  obtain ⟨R,hR,g⟩ := f b hb ε he
  refine ⟨R,hR,fun d hu => ?_⟩
  filter_upwards [g d hu,(tendsto_add_atTop_nat k).eventually (a.recovers (s:=s))] with j e v
  obtain ⟨h,c,u,l⟩ := e.1
  have p : Supported (Seed.tail (Light.original a.rows) k j) q.plan.d := by
    rw [t];exact a.input.supported (j+k)
  exact ⟨h,c,exact_initial w j p h,u,l,v⟩

end Samples
end Light

end HaefligerThurston.Fourier.Tower
