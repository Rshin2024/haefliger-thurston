import Orbit.BSummableCore
import Orbit.BCupDefs

/-! The ordered cup has an absolutely summable integrand on the chosen column. -/
noncomputable section
namespace HTOrbit.B.Test

variable {d : Shape} {G : Type} [Group G] {F : I d → G} {flatG : G → Prop}

theorem term_summable (T : Test (d := d) F flatG) (b : I d → G) :
    Summable (T.term b) := by
  refine detCup_summable (d := d) (fun x : T.Q => fun i =>
    T.W (suffix b i.val) i x - T.W (suffix b (i.val + 1)) i x) ?_
  intro i j
  exact summable_sq_sub (T.sq (suffix b i.val) i j)
    (T.sq (suffix b (i.val + 1)) i j)

end HTOrbit.B.Test
