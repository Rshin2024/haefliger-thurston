import Gap.SInterface
import Gap.SCoarse
import Gap.SError
import Gap.SIntegral
import Gap.SRates
import Gap.SRoots

/-! # Scalar trace bounds for each normalized matrix -/
noncomputable section
namespace Gap
open Filter

namespace S

theorem trc_far {N X R : ℝ} {A : Mat ℝ} (h : Params N X R)
    (hd : A.det = 1) (hb : A.Bound X)
    (hgap : 256*X^2 ≤ |A.delta| * (N*R)^2) :
    |trc N A| ≤ N * (4 * R * (160*X^3*R + 8704*X^5*N*R^2)) := by
  obtain ⟨T,hc,hr,sep,cover⟩ := roots_cover h hd hb hgap
  have hN : 0 < N := zero_lt_one.trans_le h.n
  have hX : 0 < X := zero_lt_one.trans_le h.x
  have hR : 0 < R := h.r
  rw [trc_eq h.n h.x hd hb, abs_mul, abs_of_pos hN]
  apply mul_le_mul_of_nonneg_left _ hN.le
  exact two_intervals hR (by positivity) hc sep (traceAt N A) (linAt N A)
    (traceAt_int h.n h.x hd hb)
    (fun _ hmem => linAt_int h (hr _ hmem))
    (fun _ hmem => linAt_zero h (hr _ hmem))
    (fun x hx => cover x (traceAt_support h.n h.x hd hb hx))
    (fun _ hmem _ hx => linAt_support h (hr _ hmem) hx)
    (fun _ hmem _ hx => traceAt_diff h hd hb (hr _ hmem) hx)

end S

theorem trc_bounds_of_le {X : ℝ} (hX : 2^30 ≤ X) : TrcBounds X := by
  intro N hn hu A hd hb
  have hp := S.rate_inputs hX hn
  refine ⟨(S.trc_trivial hp.n hp.x hd hb).trans (S.rate_trivial hX hu), ?_, ?_⟩
  · intro hne
    exact (S.trc_coarse hp.n hp.x hd hb hne).trans
      (div_le_div_of_nonneg_right (S.rate_coarse hX hu) (Real.sqrt_nonneg _))
  · intro hΔ
    exact (S.trc_far hp hd hb (S.rate_delta hp.x hp.n hΔ)).trans
      (S.rate_remainder hX hn)

theorem trc_bounds : ∀ᶠ X : ℝ in atTop, TrcBounds X :=
  (eventually_ge_atTop ((2:ℝ)^30)).mono fun _ hX => trc_bounds_of_le hX

end Gap
