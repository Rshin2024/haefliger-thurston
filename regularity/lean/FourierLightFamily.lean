import FourierGraphTight
/-!
# A common analytic family retaining each individual tower's genuine width
-/
noncomputable section
namespace HaefligerThurston.Fourier.Tower
open Filter Real Smooth AffinePlot.Sheets Prefix Prefix.Graded Prefix.Torus
open scoped Classical Topology ContDiff
variable {ι I J : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {t : Bootstrap.Parameters} {Q : Round.Plan ι t}
    {i r n k K : ℕ} {g : Lifts ι} {ε d : ℝ}

/-- Width is needed for frequency prices and witnesses in the selected tower.
The motion estimate uses only the upper gauges and the search order. -/
def eraseWidth (X : Bootstrap.Tower t) : Bootstrap.Tower t :=
  { X with w := fun _ => 0, wnn := fun _ => le_rfl, initWidth := (X.time_pos 0).le }

lemma erase_bounds {X : Bootstrap.Tower t} (h : X.LocalBounds) :
    (eraseWidth X).LocalBounds where
  high i _ := h.high i (X.all_ready h i)
  count i _ := by
    change 0 ≤ t.d*0+t.A*(1+X.h i)
    have := t.Ann
    have := X.h_nn i
    rw [mul_zero,zero_add];positivity

structure Light (Q : Round.Plan ι t) (J : Type) where
  τ : J → Trace Q Unit
  proper : Assembly.Rates.Proper (fun j => (τ j).family.T ((),0))
  orders : ∀ r, t.r₀≤r → ∀ᶠ j in cofinite, ((τ j).family.X ()).Good 0 r


namespace Light
variable {j : J} {q z : Row Unit} {u : Light Q J}


def family (u : Light Q J) : Family J t where
  X j := eraseWidth ((u.τ j).family.X ())
  localStep j := erase_bounds ((u.τ j).family.localStep ())
  proper := u.proper
  initial := u.orders
  size := by
    simp only [eraseWidth,zero_div]
    exact tendsto_const_nhds

def limits (u : Light Q J) (z : Row J) := (u.τ z.1).limits ((),z.2)

lemma motion (u : Light Q J) : Motion u.family u.limits :=
  ⟨fun _ _ h => h.1,fun _ _ h => h.2⟩

lemma born (h : (u.τ j).Born q g) : Actor u.limits j (2^Q.D*Q.p) g := by
  obtain ⟨l,v,e⟩ := h
  exact ⟨l,⟨v.limit,fun x hx => v.source x hx⟩,e⟩

lemma bounded (u : Light Q J) (r : ℕ) :
    ∃ C : ℝ, 1≤C ∧ ∀ j q g, (u.τ j).Born q g → torusGauge g r ≤ C := by
  obtain ⟨C,hC,h⟩ := u.motion.high_actor (2^Q.D*Q.p) r
  exact ⟨C,hC,fun _ _ _ e => h _ _ (born e)⟩

lemma variation (u : Light Q J) (r : ℕ) :
    ∃ C : ℝ, 1≤C ∧ ∀ j q, ∀ g ∈ (u.τ j).limits q,
      torusGauge g r ≤ C*Gauge.shrink (u.τ j) q := by
  obtain ⟨C,hC,h⟩ := u.motion.uniform r
  exact ⟨C,hC,fun j q _ e => h (j,q.2) _ e⟩

lemma charted (u : Light Q J) (K : ℕ) : ∀ᶠ j in cofinite, Gauge.Charted (u.τ j) K := by
  filter_upwards [u.proper.diverge.eventually (budget_eventually (2^Q.D*Q.p)
    (Gauge.threshold_pos K))] with j h
  intro v
  change Budget _ _ (((u.τ j).path ()).tower.T 0) at h
  rw [((u.τ j).path ()).first] at h
  exact h

end Light

end HaefligerThurston.Fourier.Tower
