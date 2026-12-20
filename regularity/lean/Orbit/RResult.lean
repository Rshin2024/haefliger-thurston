import Orbit.RTrial
import Orbit.MxResult

/-! # A marked profile for any admissible group of empirical actors -/
namespace HTOrbit

theorem trial {d : Shape} {x : E d} {r β a L : ℝ}
    (S : WAnalytic x r β a L) (hβ : 0 < β) (ha : 0 < a) (hL : 1 ≤ L) :
    Trial S.f := by
  refine R.trial_of_marked S ha ?_
  intro G _ _ u hu R hs hx
  exact marked_exists S hβ hL u hu R hs hx

#print axioms trial

end HTOrbit
