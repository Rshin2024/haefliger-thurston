import Gap.PAggregate
import Gap.FOutcome
import Gap.RResult

/-! Combine the arithmetic count with the pointwise estimates at a common scale. -/
namespace Gap.P
open Filter

theorem trace_at {X : ℝ} (hx : 2 ≤ X) (hs : TrcBounds X) (hn : NearSum X) :
    TraceBound X := by
  intro I inst ne p j M δ c N h _ hd hc hc' hk _ hN hN' hq hQ h4 hkX
  obtain ⟨W⟩ := word_data h hd hc hc' hk h4 hkX
  exact power_bound W h.prime.pos hx hs hn hN hN' hq hQ h4

theorem trace_of_pointwise (h : ∀ᶠ X : ℝ in atTop, TrcBounds X) :
    ∀ᶠ X : ℝ in atTop, TraceBound X := by
  filter_upwards [eventually_ge_atTop (2:ℝ),h,near_sum] with X hx hs hn
  exact trace_at hx hs hn

end Gap.P
