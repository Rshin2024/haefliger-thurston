import Orbit.WAnalytic
import Orbit.FTotal

/-! Near the axis of a color the identity tensor is uniformly
approximated by the scalar reading times a single pure tensor. -/
noncomputable section
namespace HTOrbit
open Metric

variable {d : Shape} {n : ℕ} {x : E d} {r β a L : ℝ}
  {G : Grid d n} {z : Cell d n → Tone d}

theorem axis_delta (d : Shape) {ε : ℝ} (he : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ ∀ (i : Fin d.p) (v : E d), ‖v‖ = 1 →
      ‖v - basis i‖ ≤ t → ‖power v - axis i‖ ≤ ε := by
  have hc : Continuous (power (d := d)) := by
    apply continuous_pi
    intro l
    apply continuous_finsetProd
    intro j _
    exact PiLp.continuous_apply 2 (fun _ : I d => ℝ) (l j)
  obtain ⟨t,ht,h⟩ := Metric.uniformContinuousOn_iff_le.mp
    ((isCompact_closedBall (0 : E d) 1).uniformContinuousOn_of_continuous hc.continuousOn)
    ε he
  refine ⟨t, ht, ?_⟩
  intro i v hv hd
  rw [axis, ← dist_eq_norm]
  apply h _ (mem_closedBall_zero_iff.mpr hv.le) _
    (mem_closedBall_zero_iff.mpr (by simp [basis]))
  rwa [dist_eq_norm]

private lemma axis_difference (G : Grid d n) (hz : ∀ q, Valid n (z q))
    (i : Fin d.p) (y : E d) :
    G.tensor z i 1 y - G.read z i 1 1 y • axis i =
      ∑ q, (G.amp * G.bump q y * (z q).eval i y) • (power (z q).θ - axis i) := by
  have hd : fderiv ℝ ((1 : D d) : E d → E d) y = ContinuousLinearMap.id ℝ (E d) := by
    change fderiv ℝ (id : E d → E d) y = _
    rw [fderiv_id]
  have hj : jac (1 : D d) y = 1 := by
    rw [jac, hd]
    exact LinearMap.det_id
  funext l
  simp only [Pi.sub_apply, Grid.tensor, hj, one_mul, hd, Grid.read, Equiv.Perm.one_apply,
    Pi.one_apply, mul_one, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Finset.sum_mul,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro q _
  have ht : trans (ContinuousLinearMap.id ℝ (E d)) (z q).θ = (z q).θ := by
    ext k
    change inner ℝ (z q).θ (basis k) = (z q).θ k
    simp [basis, EuclideanSpace.inner_single_right]
  rw [ht, dual, (hz q).unit, one_pow, inv_one, one_smul, mul_sub]

theorem GridData.axis_bound (hG : GridData x r β a L G) (hz : ∀ q, Valid n (z q))
    {ε : ℝ} (he : 0 < ε) (hp : ∀ q, ‖power (z q).θ - axis (z q).color‖ ≤ ε)
    (i : Fin d.p) (y : E d) :
    ‖G.tensor z i 1 y - G.read z i 1 1 y • axis i‖ ≤ |a| * ε := by
  rw [axis_difference G hz]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ q, |a| * G.bump q y * ε := by
      apply Finset.sum_le_sum
      intro q _
      have hb := hG.nonneg q y
      by_cases hi : i = (z q).color
      · have hq : |(z q).eval i y| ≤ 1 := by
          rw [Tone.eval, ite_eq_left hi]
          exact Real.abs_cos_le_one _
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, hG.amp, abs_of_nonneg hb]
        apply mul_le_mul (mul_le_of_le_one_right (by positivity) hq) _ (norm_nonneg _)
          (by positivity)
        rw [hi]
        exact hp q
      · rw [Tone.eval, ite_eq_right hi, mul_zero, zero_smul, norm_zero]
        positivity
    _ = |a| * G.total y * ε := by rw [Grid.total, Finset.mul_sum, Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (abs_nonneg _) (hG.total_le y)) he.le

open Filter
open scoped Topology

/-- No quantitative modulus for the tensor power is needed, and the
amplitude bound need not be away from zero. -/
theorem axis_approx_of {N : ℕ → ℕ} {η : ℕ → ℝ} {H : ∀ m, Grid d (N m)}
    {t : ∀ m, Cell d (N m) → Tone d} {f : Maps d} (i : Fin d.p)
    (hη : Tendsto η atTop (𝓝 0)) (hH : ∀ m, GridData x r β a L (H m))
    (hv : ∀ m q, Valid (N m) (t m q))
    (hc : ∀ m q, ‖(t m q).θ - basis (t m q).color‖ ≤ η m)
    (hf : ∀ m y, ‖form (f m) y - (H m).tensor (t m) i 1 y‖ ≤ η m) :
    err (forms f - (fun m y => (H m).read (t m) i 1 1 y • axis i)) := by
  intro ε he
  let u := ε / 2 / (|a|+1)
  have hu : 0 < u := by unfold u; positivity
  have hsmall : |a| * u ≤ ε/2 := by
    calc
      _ ≤ (|a|+1) * u := mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right zero_le_one) hu.le
      _ = ε/2 := mul_div_cancel₀ _ (by positivity)
  obtain ⟨s,hs,h⟩ := axis_delta d hu
  filter_upwards [hη.eventually (gt_mem_nhds hs),
    hη.eventually (gt_mem_nhds (half_pos he))] with m hm hm'
  intro y
  change ‖form (f m) y - (H m).read (t m) i 1 1 y • axis i‖ ≤ ε
  have hp (q : Cell d (N m)) : ‖power (t m q).θ - axis (t m q).color‖ ≤ u :=
    h _ _ (hv m q).unit ((hc m q).trans hm.le)
  rw [← dist_eq_norm]
  apply (dist_triangle _ ((H m).tensor (t m) i 1 y) _).trans
  rw [dist_eq_norm, dist_eq_norm]
  exact (add_le_add ((hf m y).trans hm'.le)
    (((hH m).axis_bound (hv m) hu hp i y).trans hsmall)).trans_eq (add_halves ε)

end HTOrbit
