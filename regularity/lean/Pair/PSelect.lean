import Pair.PChoose
import Pair.PNet
import Pair.PFeatureClose
import Pair.PBlocks
import Pair.PPoint
import Pair.PInfluence
import Pair.PTransfer
import Pair.PFormLaws
import Pair.WIntegrals

/-! Simultaneous selection of an actual grid of tones for all admissible probes. -/
namespace HTPair.P

theorem integrals (d : Shape) : Integrals d := by
  intro x r β a L C _hL hC n J G hG p k z hz
  have hW : ∀ i, i < n → Continuous (Function.uncurry (p.W i)) := fun i _ => p.cW.cont hG i
  cases k with
  | gram i j =>
    exact hG.read_mul_integrable hz p.cg p.ch hW (fun k _ => p.cV.cont hG k) i j
  | weak i =>
    have hw : LipschitzWith ⟨C,zero_le_one.trans hC⟩ p.w := by
      refine LipschitzWith.of_dist_le_mul fun y z => ?_
      rw [Real.dist_eq]
      exact p.lw y z
    exact hG.weak_integrable hz p.cg hW hw.continuous i

theorem selection (d : Shape) : Selection d := by
  have bounds := block_bound d
  have env := envelope d bounds
  have hi : Integrals d := @integrals d
  have closePt := point_close d bounds (block_close d)
  exact choose_selection d (probe_net d (feature_close d)) (influence d env hi)
    (transfer d env hi closePt)

end HTPair.P
