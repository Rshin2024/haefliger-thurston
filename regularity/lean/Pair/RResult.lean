import Pair.RTrial
import Pair.ZLong

/-! # The two-color coefficient data for every marked trial -/
namespace HTPair

theorem trial {d : Shape} {x : E d} {r β a L : ℝ}
    (S : WAnalytic x r β a L) (hβ : 0 < β) (ha : 0 < a) (hL : 1 ≤ L) :
    Trial S.f :=
  R.trial_of_long S hβ ha hL Z_long

#print axioms trial

end HTPair
