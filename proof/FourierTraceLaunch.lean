import FourierGaugeLists
import FourierSeedComplete
/-!
# Single and simultaneous launches directly give the smooth interpretation
-/
noncomputable section
namespace HaefligerThurston.Fourier.Tower
open Filter Real Smooth Prefix Prefix.Graded Prefix.Torus AffinePlot.Sheets
open Wall Wall.Tuples Wall.Tuples.Bridge Wall.Tuples.Paired Wall.Tuples.Tensor
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open scoped Classical Topology ContDiff
variable {ι I J : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {t : Bootstrap.Parameters} {Q : Round.Plan ι t}
  {a : Bootstrap.Seed t (Round.Frame ι)} {i j r : ℕ} {g : Lifts ι}

namespace Seed
variable {b : Prefix.Phase.Frame ι} {v : Pass.Solution b}
    {T : ℝ} {cap n K : ℕ} {x : Normal (Actual ι)}

def Launch.trace (h : Launch v T cap n x) : Trace v.plan Unit where
  seed _ := h.seed
  path _ := h.run
  start _ := h.start.start
  positive _ r := by rw [h.costs];exact Pass.cost_one _ _
  initial := Problem.single_data _

lemma Launch.charted (h : Launch v T cap n x)
    (e : Budget (2^v.plan.D * v.plan.p) (Gauge.threshold K) T) :
    Gauge.Charted h.trace K := fun _ => by
  change Budget _ _ h.seed.T₀
  rwa [h.time]

def Begins (v : Pass.Solution b) (d : ℕ) (α W : ℝ) :=
  ∀ᶠ T : ℝ in atTop, ∀ (cap n : ℕ), v.parameters.r₀ ≤ cap → (n:ℝ)≤exp (W*T) →
    ∀ x : Normal (Actual ι),
    Terms (simplex (source ι α T v.parameters.r₀) d) n x →
    (Refinement.Tuples.translations _).q (Tuples.d _ x)=0 →
    ∃ h : Launch v T cap n x, Gauge.Charted h.trace (Diagram.diagramRate v.plan.p)

theorem smooth_tower (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (d : ℕ) (hd : 0<d) (h : d≤Fintype.card ι) :
    ∃ α : ℝ, 0<α ∧ ∀ W : ℝ, 0≤W →
      ∃ v : Pass.Solution (Prefix.Phase.standard ι), v.plan.d=d ∧ v.plan.α=α ∧
      v.plan.W₀=W+1 ∧ Begins v d α W := by
  obtain ⟨α,e,q⟩ := complete ι d hd h
  refine ⟨α,e,fun W hw => ?_⟩
  obtain ⟨v,a,b,c,u⟩ := q W hw
  refine ⟨v,a,b,c,?_⟩
  filter_upwards [u,budget_eventually (2^v.plan.D*v.plan.p)
    (Gauge.threshold_pos (Diagram.diagramRate v.plan.p))] with T hu ht
  intro cap n hc hn x hx hcy
  obtain ⟨y⟩ := hu cap n hc hn x hx hcy
  exact ⟨y,y.charted ht⟩

end Seed

end HaefligerThurston.Fourier.Tower
