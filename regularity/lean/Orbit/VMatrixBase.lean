import Orbit.VHilbert
import Orbit.VMassMeas
import Orbit.VMassRebase

/-! Measurability and change of anchor for rectangular and square orbit matrices. -/

noncomputable section
namespace HTOrbit.V

variable {G J : Type} [Group G] [Countable G]

/-- A column-to-rows operator whose entries are measurable at every pair of
representatives and are unchanged by a simultaneous change of anchor. -/
structure Compatible (s : Space G)
    (U : ∀ x : s.X, H (s.O x) →L[ℝ] H (J × s.O x)) : Prop where
  meas : ∀ (j : J) (a b : G),
    Measurable (fun x => entry (U x) (j, s.rep x a) (s.rep x b))
  equiv : ∀ (x : s.X) (h : G) (j : J) (a b : s.O x),
    entry (U (s.T h x)) (j, s.reb x h a) (s.reb x h b) = entry (U x) (j, a) b

/-- The square case of the same entry conditions. -/
structure Square (s : Space G)
    (P : ∀ x : s.X, H (s.O x) →L[ℝ] H (s.O x)) : Prop where
  meas : ∀ (a b : G), Measurable (fun x => entry (P x) (s.rep x a) (s.rep x b))
  equiv : ∀ (x : s.X) (h : G) (a b : s.O x),
    entry (P (s.T h x)) (s.reb x h a) (s.reb x h b) = entry (P x) a b

end HTOrbit.V

