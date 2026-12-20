import Gap.WLinkAE
import Gap.WScalar
import Gap.WDet

/-! The ambient inverse half-density average agrees on the output ball with
the coordinatewise transform of every almost-everywhere representative. -/

noncomputable section
namespace Gap.W
open Critical.Spectral MeasureTheory

theorem Family.link {n r : ℕ} {δ e b : ℝ} {S : ScalarData δ e} (G : Family S n r b)
    (hδ : δ ≤ 1/16) (hb : b ≤ 1/32) (z : Hn n) (f : E n → ℝ)
    (hz : (z : E n → ℝ) =ᵐ[volume] f) :
    ∀ᵐ x : E n, ‖x‖ ≤ 9/4 →
      G.op z x = trf S n (fun y => f (WithLp.toLp 2 y)) (WithLp.ofLp x) := by
  filter_upwards [G.op_ae z f hz] with x hx
  intro h
  rw [hx, trf]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hj := jac_prod hδ (fun j => S.A (i j)) (fun j => S.near (i j))
    (fun j => S.det (i j)) (G.g i) (G.agree i) x h
  rw [hj, ← mul_assoc, ← G.coeff_prod hb theta_one i x h, G.agree i x (h.trans (by norm_num))]
  rfl

end Gap.W
