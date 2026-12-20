import Family.WInfluence
import Family.WPoint
import Family.WExpected
import Family.WTransfer
import Family.WEnvelope
import Family.WMat
import Family.WChoose
import Family.WClose
import Family.FGrid
import Family.STone
import Family.PSelect

/-! # Deterministic choice of the two color signals

Use the integrated derivative comparison before selecting the finite
alphabet. The common assignment on each chosen grid controls every
test with the prescribed bound, including tests chosen after the grid. -/

namespace HTFamily

theorem select_matches {d : ℕ} [NeZero d] : Matches d := by
  have hm : MatCosts d := mat_costs
  have env : Envelope d := envelope hm
  have step : GridPick d := P.grid_pick (influence env)
    (expected env (wave_point hm)) (transfer env hm (wave_close hm)) tone_exists
  exact choose_matches F.grid_exists step

end HTFamily

