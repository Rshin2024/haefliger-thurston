import Peak.PChoose
import Peak.PNet
import Peak.PFeatureClose
import Peak.PPacket
import Peak.PBlocks
import Peak.PPoint
import Peak.PInput
import Peak.PInfluence
import Peak.PTransfer
import Peak.PContinuous
import Peak.WIntegrals

/-! One assignment simultaneously controls all masked tests.
The constants are uniform in the finite tone law and all its valid samples. -/
namespace Peak.P

theorem integrals (d : Shape) : Integrals d := by
  intro x r β a L C hL hC n J G hG p k z hz
  have hW := form_cont hL hC hG p.cW
  cases k with
  | gram i j =>
    exact hG.probe_dot_integrable hz p.cg p.ch hW (form_cont hL hC hG p.cV) i j
  | first => exact hG.first_integrable hz p.cg hW
  | second i => exact hG.second_integrable hz p.cg hW i

theorem selection (d : Shape) : Selection d := by
  have packet := packet_bounds d
  have bounds := block_bound d packet
  have env := envelope d bounds
  have hi : Integrals d := @integrals d
  have closePt := point_close d bounds (block_close d packet (input_close d))
  exact choose_selection d (probe_net d (feature_close d)) (influence d env hi)
    (transfer d env hi closePt)

end Peak.P
