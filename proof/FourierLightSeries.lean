import FourierLightResult
import FourierSeedResult
/-!
# Cut thresholds for simultaneous towers with their original levels and width bounds
-/
noncomputable section
namespace HaefligerThurston.Fourier.Tower
open Filter Real Smooth AffinePlot.Sheets Prefix Prefix.Graded Prefix.Torus
open scoped Classical Topology ContDiff
variable {ι I J : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {t : Bootstrap.Parameters} {Q : Round.Plan ι t}
    {i r n k K : ℕ} {g : Lifts ι} {ε d : ℝ}

namespace Light
variable {j : J} {q z : Row Unit} {u : Light Q J}


def one (τ : Trace Q J) (j : J) : Trace Q Unit where
  seed _ := τ.seed j
  path _ := τ.path j
  start _ := τ.start j
  positive _ := τ.positive j
  initial := Problem.single_data _

def ofTrace (τ : Trace Q J) : Light Q J where
  τ := one τ
  proper := τ.family.proper
  orders := τ.family.initial

theorem on_trace (τ : Trace Q J) (N b : ℕ) (he : 0<ε) :
    ∃ R : Gauge.Rates, R.small≤ε ∧ ∀ d : ℝ, 0<d → ∀ᶠ j in cofinite,
      Prepared (one τ j) R N b ∧ ∀ i, Gauge.shrink τ (j,i) ≤ d := by
  obtain ⟨R,hR,h⟩ := (ofTrace τ).prepare N b he
  refine ⟨R,hR,fun d hd => ?_⟩
  filter_upwards [h d hd] with j e
  exact ⟨e.1,fun i => e.2 ((),i)⟩

open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
variable {Z : Prefix.Phase.Frame ι} {v : Pass.Solution Z}
    {z : ℕ→Normal (Actual ι)} {l : ℕ→ℕ} {m : ℕ}

theorem series (e : Seed.Result v l z m) (N b : ℕ) (he : 0<ε) :
    ∃ R : Gauge.Rates, R.small≤ε ∧ ∀ d : ℝ, 0<d → ∀ᶠ j in atTop,
      Prepared (e.input.entry j).trace R N b ∧
      (∀ i, Gauge.shrink e.input.trace (j,i)≤d) ∧
      e.levels.ρ (Tower.start j)=l j ∧
      Diagram.BoundsInLimit (e.input.entry j).run (z j) := by
  obtain ⟨R,hR,h⟩ := on_trace e.input.trace N b he
  refine ⟨R,hR,fun d hd => ?_⟩
  have a := h d hd
  rw [Nat.cofinite_eq_atTop] at a
  filter_upwards [a,e.prescribed] with j u v
  exact ⟨u.1,u.2,v,e.bounds _⟩

end Light

end HaefligerThurston.Fourier.Tower
