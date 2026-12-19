import FourierLightAttempts
import FourierLightActors
/-!
# Ordinary startup with a prescribed cut budget and an arbitrary subsequent smallness test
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


structure Result (v : Pass.Solution Z) (x : Chain (Space ι) (p+1)) (W : ℝ)
    (N b j : ℕ) (R : Gauge.Rates) (d : ℝ) where
  input : Attempt v x W j
  levels : Levels input.entry.trace.family
  bounds : Diagram.BoundsInLimit input.entry.run input.origin.x
  prepared : Prepared input.entry.trace R N b
  small : ∀ q, Gauge.shrink input.entry.trace q≤d
  empty : input.entry.trace.Empty
  price : Assembly.Rates.Cost levels.weight.val (fun q => (Gauge.cost input.entry.trace q:ℝ))
  axes : ∃ K : Row Unit→ℝ, Assembly.Rates.Cost levels.weight.val K ∧
    ∀ q a, ∀ i∈(input.entry.trace.frame q).axes a, ‖i‖ ≤ K q

theorem activate (hx : differential p x=0)
    (hd : v.plan.d=p+1) (hα : 0<v.plan.α) (hW : v.plan.W₀=W+1)
    (hw : 2*((p+1:ℕ):ℝ)*v.plan.α<W) (N b : ℕ) (h : 0<ε) :
    ∃ R : Gauge.Rates, R.small≤ε ∧ ∀ d : ℝ, 0<d → ∀ᶠ j in atTop,
      Nonempty (Result v x W N b j R d) := by
  let s := fun j => Classical.choice (attempt hx hd hα hW hw j)
  obtain ⟨R,hR,u⟩ := Attempt.all s N b h
  refine ⟨R,hR,fun d hd => ?_⟩
  filter_upwards [u d hd] with j e
  obtain ⟨a,b,c,f,⟨L⟩⟩ := e
  exact ⟨s j,L,c,a,b,f,(s j).entry.trace.cost L,(s j).entry.trace.axis_cost f L⟩

theorem universal (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (p : ℕ) (h : p+1≤Fintype.card ι) :
    ∃ (v : Pass.Solution (Prefix.Phase.standard ι)) (W : ℝ),
      v.plan.d=p+1 ∧ 0<v.plan.α ∧ v.plan.W₀=W+1 ∧ 2*((p+1:ℕ):ℝ)*v.plan.α<W ∧
      ∀ x : Chain (Space ι) (p+1), differential p x=0 → ∀ N b : ℕ, ∀ ε : ℝ, 0<ε →
      ∃ R : Gauge.Rates, R.small≤ε ∧ ∀ d : ℝ, 0<d → ∀ᶠ j in atTop,
        Nonempty (Result v x W N b j R d) := by
  obtain ⟨A,hA,g⟩ := Seed.complete ι _ (Nat.zero_lt_succ _) h
  let W := 2*((p+1:ℕ):ℝ)*A+1
  obtain ⟨v,hd,ha,hW,_⟩ := g W (by unfold W;positivity)
  have hα := ha.symm ▸ hA
  have hw : 2*((p+1:ℕ):ℝ)*v.plan.α<W := by rw [ha];exact lt_add_one _
  exact ⟨v,W,hd,hα,hW,hw,fun _ hx N b _ h => activate hx hd hα hW hw N b h⟩

lemma reduce {j : ℕ} {R : Gauge.Rates} (a : Result v x W N b j R d)
    (f : ∃ y : Chain (Space ι) (p+2), differential (p+1) y =
      liftBar (p+1) (AffinePlot.Stairs.send (undo (inclusion ι))
        ((translations _).q a.input.origin.x))) :
    ∃ z, differential (p+1) z=x := by
  obtain ⟨y,hy⟩ := f
  exact ⟨y-a.input.origin.chain,by rw [map_sub,hy,a.input.origin.recovers,sub_sub_cancel]⟩

end Light

end HaefligerThurston.Fourier.Tower
