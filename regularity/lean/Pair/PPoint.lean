import Pair.PBlockDefs

/-! Bounds for the two scalar products used in the observations. -/
namespace HTPair.P
open Metric Filter

theorem envelope (d : Shape) (hb : BlockBound d) : Envelope d := by
  intro a C ha hC
  obtain ⟨K, hK, bound⟩ := hb a C ha hC
  have hM : 1 ≤ max C K := hC.trans (le_max_left _ _)
  refine ⟨max C K * K, one_le_mul_of_one_le_of_one_le hM hK, ?_⟩
  intro n J G x r β L hG p k z hz y
  cases k with
  | gram i j =>
    obtain ⟨hi, off⟩ := bound hG p.cg p.cW hz i y
    have hj := (bound hG p.ch p.cV hz j y).1
    simp only [point, ← Real.norm_eq_abs, norm_mul]
    exact ⟨mul_le_mul (hi.trans (le_max_right ..)) hj (norm_nonneg _) (zero_le_one.trans hM),
      fun hy => by rw [off hy, zero_mul]⟩
  | weak i =>
    obtain ⟨hi, off⟩ := bound hG p.cg p.cW hz i y
    rw [Real.norm_eq_abs] at hi
    simp only [point, abs_mul]
    exact ⟨mul_le_mul ((p.cw y).trans (le_max_left ..)) hi (abs_nonneg _) (zero_le_one.trans hM),
      fun hy => by rw [off hy, mul_zero]⟩

private theorem product_close {u v u' v' M η ε : ℝ}
    (step : M * η + η * M ≤ ε) (hu : ‖u‖ ≤ M) (hv : ‖v'‖ ≤ M)
    (du : ‖u - u'‖ ≤ η) (dv : ‖v - v'‖ ≤ η) :
    |u * v - u' * v'| ≤ ε := by
  simp only [Real.norm_eq_abs] at hu hv du dv
  refine (abs_sub_le _ (u * v') _).trans (le_trans ?_ step)
  rw [← mul_sub, ← sub_mul, abs_mul, abs_mul]
  exact add_le_add (mul_le_mul hu dv (abs_nonneg _) ((abs_nonneg _).trans hu))
    (mul_le_mul du hv (abs_nonneg _) ((abs_nonneg _).trans du))

theorem point_close (d : Shape) (hb : BlockBound d) (hc : BlockClose d) : PointClose d := by
  intro x r β a L C J ε hr hβ ha hL hC he
  obtain ⟨K, hK, bound⟩ := hb a C ha hC
  let M := max C K
  have hM : 0 < M := zero_lt_one.trans_le (hK.trans (le_max_right ..))
  let η := ε / (2 * M)
  have hη : 0 < η := div_pos he (by positivity)
  have step : M * η + η * M ≤ ε := by
    rw [mul_comm η M, ← two_mul, ← mul_assoc]
    exact (mul_div_cancel₀ _ (by positivity : 2 * M ≠ 0)).le
  obtain ⟨δ, hδ, closeBlock⟩ := hc x r β a L C J η hr hβ ha hL hC hη
  refine ⟨min δ η, lt_min hδ hη, ?_⟩
  filter_upwards [closeBlock] with n closeAt
  intro G hG z hz p q hpq k y hy
  obtain ⟨cg, ch, cW, cV, cw⟩ := hpq
  have dW : maskClose p.W q.W (radius x r C) n δ :=
    fun j hj t ht v => (cW j hj t ht v).trans (min_le_left ..)
  have hread (i : Fin d.p) := closeAt hG p.cg q.cg p.cW q.cW cg dW hz i y hy
  cases k with
  | gram i j =>
    have dV : maskClose p.V q.V (radius x r C) n δ :=
      fun l hl t ht v => (cV l hl t ht v).trans (min_le_left ..)
    exact product_close step ((bound hG p.cg p.cW hz i y).1.trans (le_max_right ..))
      ((bound hG q.ch q.cV hz j y).1.trans (le_max_right ..)) (hread i)
      (closeAt hG p.ch q.ch p.cV q.cV ch dV hz j y hy)
  | weak i =>
    have hyR : y ∈ closedBall (0 : E d) (radius x r C) := by
      refine mem_closedBall.mpr ((mem_closedBall.mp hy).trans ?_)
      unfold core radius
      linarith
    have hw : ‖p.w y‖ ≤ M := by rw [Real.norm_eq_abs]; exact (p.cw y).trans (le_max_left ..)
    have dw : ‖p.w y - q.w y‖ ≤ η := by
      rw [Real.norm_eq_abs]
      exact (cw y hyR).trans (min_le_right ..)
    exact product_close step hw ((bound hG q.cg q.cW hz i y).1.trans (le_max_right ..))
      dw (hread i)

end HTPair.P
