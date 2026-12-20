import Range.Base
import FiniteCritical.CalculusCompression
import FiniteDirect.TransportJets
namespace HTRange.C
open FiniteTransport Critical.Component Critical.Calculus Metric Filter
open scoped ContDiff unitInterval
theorem scale_path (n r : ℕ) (R : ℝ) (_hR : 0 < R) :
    ∃ a : Paths (E n) r, Set.MapsTo (a.val 1) (closedBall 0 R) (closedBall 0 1) := by
  obtain ⟨p, hp, _, _, hin⟩ := relativeCompression (E n) R
    (show (0 : ℝ) < 1/2 by norm_num) (show (1 : ℝ)/2 < 1 by norm_num)
  have hj : LocalJoint r (fun s : Δ 1 => (p (clock s) : E n → E n)) := by
    have hc : ContDiff ℝ r (fun z : Parameters 1 × E n => p (z.1 1) z.2) :=
      (hp.forward.of_le (by simp)).comp
        (((contDiff_apply ℝ ℝ (1 : Fin 2)).comp contDiff_fst).prodMk contDiff_snd)
    exact fun _ _ => ⟨Set.univ, univ_mem, _, hc.contDiffOn, fun _ _ _ => rfl⟩
  have hf : Family r (fun s : Δ 1 => p (clock s)) := by
    refine ⟨⟨max R 1 + 1, ?_⟩, hj.jets, fun t => (hp.back _).of_le (by simp)⟩
    intro s x hx
    exact hp.outside _ _ (lt_of_not_ge (mt mem_closedBall_zero_iff.mpr hx))
  have h : Family r (fun t : I => p t) := by
    simpa only [Function.comp_def, Homeomorph.apply_symm_apply] using
      hf.precomp clock.symm.continuous
  exact ⟨⟨fun t => p t, hp.initial, h⟩, fun _ hx => ball_subset_closedBall (hin hx)⟩
end HTRange.C
