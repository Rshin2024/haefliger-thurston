import Pair.BDetectCore
import Pair.BCup

/-! The normalized real detector supplied by a pair of permutation cocycles. -/
namespace HTPair.B

variable {G : Type} [Group G] {F : Fin 2 → G} {flatG : G → Prop}

theorem Test.detect (T : Test F flatG) (hc : ∀ i j, F i * F j = F j * F i) :
    Detect F flatG :=
  detect_of_pair T.cup T.cup_rule (T.cup_hit hc) T.cup_miss T.cup_zero

end HTPair.B
