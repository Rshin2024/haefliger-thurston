import Pair.VRowsCore
import Pair.QEnergy

/-! # The cotangent rows satisfy the selection hypotheses -/
namespace HTPair.Coeffs

variable {d : Shape} {G : Type} [Group G] [Countable G]
    {P : Dynamics d G} {F : Fin d.p → G} {flatG : G → Prop}
    (D : Coeffs P F flatG)

/-- The change on the exceptional null set preserves every original coefficient. -/
theorem K_eq (j : G × Fin d.p) :
    ∀ᵐ x ∂P.measure, ∀ a, D.K j x a = D.Kraw j x a :=
  D.K_eq_of_energy j (D.low_sum j)

/-- Every finite untied sum of the lifted scalar squares has the required bounds. -/
theorem rows : HTOrbit.V.Rows P.space D.K :=
  D.rows_of_energy D.low_sum

end HTPair.Coeffs
