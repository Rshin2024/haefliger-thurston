import Pair.SOscAux
import Pair.SL1
import Pair.SExt

/-! The uniform inverse-frequency estimate for bounded Lipschitz tests. -/
namespace HTPair.S

theorem osc_decay {d : Shape} {C : ℝ} {F : Freq d → ℝ} (hC : 1 ≤ C) (h : Test C F)
    (v : E d) : |osc v F| * ‖v‖ ≤ cost d C :=
  osc_decay_of_shift hC h.ext_int (mass_real_pos d) v (h.ext_osc v) (ext_shift hC h)

end HTPair.S
