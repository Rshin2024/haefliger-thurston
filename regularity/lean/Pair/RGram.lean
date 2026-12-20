import Pair.RGramTarget
import Pair.RProbe

/-! The compact mark law for pairs of empirical probes. -/
noncomputable section
namespace HTPair.R
open MeasureTheory Filter
open scoped Topology

variable {d : Shape} {G : Type} [Group G] {a : G →* Maps d}
    {x : E d} {r β amp L R : ℝ} (W : WAnalytic x r β amp L)
    (P : Marked d G a W.N W.G R)

/-- The same color contributes its marked density. Different colors are orthogonal
in the limit, for all pairs of actors and continuous tests. -/
theorem probes_gram (ha : ∀ g, uniformD (a g))
    (i j : Fin d.p) (g h : G) (V U : C(P.Y × Freq d,ℝ)) :
    Tendsto (fun m => ∫ z, probes W P i g V m z * probes W P j h U m z)
      (hyperfilter ℕ).toFilter (𝓝 (if i = j then
        ∫ y, amp^2/(2*(d.p:ℝ)) * (P.B g y.1)^2 * P.E g h y.1 * V y * U y ∂P.μ.prod (law d) else 0)) := by
  have he := (W.gram i j (a g) (a h) _ _ (ha g) (ha h) (P.approx V) (P.approx U)).mono_left
    Nat.hyperfilter_le_atTop
  have ht := gram_target W P i j g h V U
  simpa only [sub_add_cancel, zero_add, Grid.gram, probes] using he.add ht

end HTPair.R
