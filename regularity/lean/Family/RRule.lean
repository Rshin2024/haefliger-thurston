import Family.RTransport
import Family.RLower

/-! The transport law for the two test families. Weak convergence removes
the lower derivatives. The curl estimate handles the top derivative. -/
noncomputable section
namespace HTFamily

theorem waveRule {d : ℕ} [NeZero d] : WaveRule d := by
  intro N G z x r β m L _ _ _ hL hN hG ht hgood hweak i a w g h ha hw hg hh
  have hu := hgood i a ha
  have hv := hgood i (a*h⁻¹) (ha.mul hh.inv)
  have hlo := r_lower (batchT N G z i a) g h w hg hh hw hu
    (fun v hv l => hweak i a v l ha hv)
  have htop := r_transport hL hN hG ht i ha hw hg hh hu hv
  simpa only [sub_add_sub_cancel, add_zero] using hlo.add htop

end HTFamily
