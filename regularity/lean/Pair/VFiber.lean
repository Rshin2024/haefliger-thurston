import Pair.VWeight
import Pair.QAction

/-! # The terminal frequency window as a probability fiber for column selection -/

noncomputable section
namespace HTPair.Dynamics

variable {d : Shape} {G : Type} [Group G]

def fiber (P : Dynamics d G) : V.Fiber P.space P.μ (law d) where
  point := P.point
  point_meas := P.point_meas
  push := P.point_le
  tie := P.tie
  same _ _ _ _ := Iff.rfl
  weight := P.weight
  weight_meas a y := (P.weight_continuous a y (P.cov_cont a y)).measurable
  weight_sq a y := P.weight_square_integrable a y (P.cov_cont a y)
  bound := P.weight_bound P.cov_cont P.cov_map

end HTPair.Dynamics
