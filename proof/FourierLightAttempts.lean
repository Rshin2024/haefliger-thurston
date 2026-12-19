import FourierLightStart
import FourierLightDisplay
/-!
# One analytic envelope for a cofinal collection of full-width ordinary towers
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


variable {Z : Prefix.Phase.Frame ι} {v : Pass.Solution Z}
    {x : Chain (Space ι) (p+1)}


namespace Attempt
variable (s : ∀ j, Attempt v x W j)

lemma time (j : ℕ) : (s j).entry.trace.family.T ((),0)=(s j).T :=
  (s j).entry.run.first.trans (s j).entry.time

lemma diverges : Tendsto (fun j => (s j).T) cofinite atTop := by
  rw [Nat.cofinite_eq_atTop]
  exact tendsto_atTop_mono (fun j => (s j).large) tendsto_natCast_atTop_atTop

lemma orders (r : ℕ) (hr : v.parameters.r₀≤r) :
    ∀ᶠ j in cofinite, ((s j).entry.trace.family.X ()).Good 0 r := by
  have h : ∀ᶠ j in cofinite, r≤j := by
    rw [Nat.cofinite_eq_atTop];exact eventually_ge_atTop _
  filter_upwards [h,(diverges s).eventually (tendsto_exp_atTop.eventually_ge_atTop
    (Pass.cost v.plan r))] with j hj c
  let e := (s j).entry
  let u := e.run
  have f := hr.trans hj
  have l := hj.trans (le_max_right v.parameters.r₀ j)
  refine ⟨?_,hr,?_,?_⟩
  · change r≤e.seed.cap₀+0
    rw [e.cap_eq];exact l
  · change (u.stage 0).M r≤exp (v.parameters.B*u.tower.T 0)
    rw [u.start]
    exact ((s j).high r l).trans (one_le_exp_iff.mpr
      (mul_nonneg v.parameters.Bpos.le (u.tower.time_pos _).le))
  · change e.seed.c r ≤ exp (u.tower.T 0)
    rw [e.costs,u.first,e.time];exact c

def light : Light v.plan ℕ where
  τ j := (s j).entry.trace
  proper T := by
    have h : ∀ᶠ j in cofinite, ¬(s j).entry.trace.family.T ((),0)≤T := by
      filter_upwards [(diverges s).eventually (eventually_gt_atTop T)] with j e
      rw [time];exact e.not_ge
    simpa only [not_not] using eventually_cofinite.mp h
  orders := orders s

lemma empty (j : ℕ) : (s j).entry.trace.Empty := by
  intro u
  obtain ⟨y,he,_⟩ := (s j).entry.initial
  change ∀ i, (s j).entry.seed.start.payload.axes i=∅
  rw [he]
  exact fun _ => rfl

lemma levels (j : ℕ) : Nonempty (Levels (s j).entry.trace.family) :=
  levels_finite _ (growth v.plan)

theorem all (N b : ℕ) (he : 0<ε) :
    ∃ R : Gauge.Rates, R.small≤ε ∧ ∀ d : ℝ, 0<d → ∀ᶠ j in atTop,
      Prepared (s j).entry.trace R N b ∧
      (∀ q, Gauge.shrink (s j).entry.trace q≤d) ∧
      Diagram.BoundsInLimit (s j).entry.run (s j).origin.x ∧
      (s j).entry.trace.Empty ∧ Nonempty (Levels (s j).entry.trace.family) := by
  obtain ⟨R,hR,f⟩ := (light s).prepare N b he
  refine ⟨R,hR,fun d hd => ?_⟩
  rw [←Nat.cofinite_eq_atTop]
  filter_upwards [f d hd] with j e
  exact ⟨e.1,e.2,Diagram.telescope _,empty s j,levels s j⟩

end Attempt
end Light

end HaefligerThurston.Fourier.Tower
