import Range.TJoin

/-! A forward shift has constant derivative on the closure of its source slots. -/
namespace HTRange
open FiniteTransport Metric Filter
open scoped Topology ContDiff

theorem Grid.move_fderiv {p n d B : ℕ} (g : Grid p n d B) (S : Set (Addr p)) (w : Addr p)
    {F : E n → E n} (hF : ContDiff ℝ (d+1) F)
    (h : ∀ a ∈ S, ∀ y : E n, ‖y‖ ≤ 1 → F (g.chart a y) = g.chart (join B a w) y)
    (x : E n) (hx : x ∈ g.K S) :
    fderiv ℝ F x = g.q ^ w.1 • ContinuousLinearMap.id ℝ (E n) := by
  have hc : IsClosed {z | fderiv ℝ F z = g.q ^ w.1 • ContinuousLinearMap.id ℝ (E n)} :=
    isClosed_eq (hF.continuous_fderiv (by simp)) continuous_const
  unfold K at hx
  refine closure_minimal ?_ hc hx
  refine Set.iUnion_subset fun a => Set.iUnion_subset fun ha => ?_
  have hr : 0 < g.rad a := pow_pos g.pos _
  have hj : g.rad (join B a w) = g.q ^ w.1 * g.rad a := by
    unfold rad
    rw [← pow_add]
    change g.q ^ (a.1 + w.1 + 1) = g.q ^ (w.1 + (a.1 + 1))
    rw [Nat.add_comm a.1 w.1, Nat.add_assoc]
  rw [slot, ← closure_ball _ hr.ne']
  refine closure_minimal ?_ hc
  intro z hz
  have hd : HasFDerivAt (fun y => g.center (join B a w) + g.q ^ w.1 • (y - g.center a))
      (g.q ^ w.1 • ContinuousLinearMap.id ℝ (E n)) z :=
    (((hasFDerivAt_id z).sub_const (g.center a)).const_smul (g.q ^ w.1)).const_add _
  refine (hd.congr_of_eventuallyEq ?_).fderiv
  filter_upwards [isOpen_ball.mem_nhds hz] with y hy
  have hu : ‖(g.rad a)⁻¹ • (y - g.center a)‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), inv_mul_le_one₀ hr,
      ← dist_eq_norm]
    exact (mem_ball.mp hy).le
  have he := h a ha _ hu
  rw [chart, smul_inv_smul₀ hr.ne', add_sub_cancel, chart, hj, mul_smul,
    smul_inv_smul₀ hr.ne'] at he
  exact he

end HTRange
