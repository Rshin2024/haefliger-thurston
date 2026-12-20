import Pair.SPhase
import Pair.SQuad
import Pair.SLip
import Pair.SOsc
import Pair.SNear
import Pair.SDyad
import Pair.SCombine

/-! # A finite quadrature for frequency-dependent conditional pair moments

The same finite sample is used on every band and in each color. The
quadrature error is uniform over bounded Lipschitz profiles, including
their products with the oscillatory kernel at the highest allowed band. -/
noncomputable section
namespace HTPair
open MeasureTheory Filter

namespace S

theorem empirical (d : Shape) {C η : ℝ} (hC : 1 ≤ C) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∃ (α : Type) (_ : Fintype α) (_ : Nonempty α)
      (q : α → Freq d), Empirical q n C η := by
  have hp : 0 ≤ cost d C := by unfold cost; positivity
  filter_upwards [eventually_gt_atTop (0:ℕ), dyad hC hp (half_pos hη)] with n hn hdy
  have hL : 1 ≤ C + C * (wh n ^ 11 * C) :=
    hC.trans (le_add_of_nonneg_right (by unfold wh; positivity))
  obtain ⟨α,hα,hne,q,hq⟩ := quad d hL (half_pos hη)
  refine ⟨α,hα,hne,q,?_⟩
  intro y z hyz F hF
  let V (k : Fin n) := band n k.val • (y-z)
  let g (k : Fin n) := osc (V k) (F k)
  have hd := hdy (dist y z) dist_nonneg g (fun k => by
    rw [← band_norm]
    exact osc_decay hC (hF k) (V k))

  refine avg_error hn _ g _ _ ?_ ?_ hd
  · intro k
    exact hq _ (cos_test hC (hF k) n k hyz)
  · intro k
    exact osc_near hC (hF k) n k.val y z

end S

theorem tone_exists (d : Shape) : ToneExists d := by
  intro C η hC hη
  filter_upwards [S.empirical d hC hη] with n hn
  obtain ⟨α,hα,hne,q,hq⟩ := hn
  exact S.phase_law q hη hq

end HTPair
