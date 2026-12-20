import Orbit.VHilbert

/-! A square-summable majorant upgrades convergence of coefficients to convergence in norm. -/
noncomputable section
namespace HTOrbit.V
open Filter
open scoped Topology Classical

variable {ι κ : Type}

private theorem norm_tends_to_zero (f : H ι) (u : ℕ → H ι)
    (hl : ∀ i, Tendsto (fun m => u m i) atTop (𝓝 0))
    (hd : ∀ m i, (u m i)^2 ≤ 4 * (f i)^2) :
    Tendsto (fun m => ‖u m‖) atTop (𝓝 0) := by
  have hsq : Tendsto (fun m => ‖u m‖^2) atTop (𝓝 0) := by
    have hs : Summable (fun i => 4 * (f i)^2) := (sq_summable f).mul_left 4
    refine Metric.tendsto_nhds.mpr ?_
    intro ε hε
    obtain ⟨D, hD⟩ := ((Metric.tendsto_nhds.mp hs.hasSum) (ε/2) (by positivity)).exists
    have hpart : Tendsto (fun m => ∑ i ∈ D, (u m i)^2) atTop (𝓝 0) := by
      simpa using tendsto_finsetSum D (f := fun i m => (u m i)^2) (fun i _ => (hl i).pow 2)
    filter_upwards [hpart.eventually (gt_mem_nhds (half_pos hε))] with m hm
    have h := (hs.sub (sq_summable (u m))).sum_le_tsum D
      (fun i _ => sub_nonneg.mpr (hd m i))
    rw [Finset.sum_sub_distrib, hs.tsum_sub (sq_summable (u m)), sq_tsum] at h
    rw [Real.dist_eq, abs_lt] at hD
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)]
    linarith
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsq.sqrt

/-- A row converges strongly on the allowed coordinates. Its pairings with unit-ball
vectors supported there agree in the limit with a coordinate of the operator values. -/
theorem high_limit_aux (r : H ι) (B : ℕ → H ι →L[ℝ] H κ) (a : κ) (S : ι → Prop)
    (hl : ∀ i, S i → Tendsto (fun m => entry (B m) a i) atTop (𝓝 (r i)))
    (hd : ∀ m i, |entry (B m) a i| ≤ |r i|)
    (hzero : ∀ m i, ¬ S i → B m (δ i) = 0)
    (w : ℕ → H ι) (hw : ∀ m, ‖w m‖ ≤ 1) (hs : ∀ m i, ¬ S i → w m i = 0)
    (hb : Tendsto (fun m => ‖B m (w m)‖) atTop (𝓝 0)) :
    Tendsto (fun m => inner ℝ r (w m)) atTop (𝓝 0) := by
  let f (i : ι) : ℝ := if S i then r i else 0
  have hf (D : Finset ι) : ∑ i ∈ D, (f i)^2 ≤ ‖r‖^2 := by
    rw [← sq_tsum]
    refine (Finset.sum_le_sum (g := fun i => (r i)^2) ?_).trans
      ((sq_summable r).sum_le_tsum D fun _ _ => sq_nonneg _)
    intro i _
    unfold f
    split
    · exact le_rfl
    · simpa using sq_nonneg (r i)
  let v := ofSq f hf
  let u (m : ℕ) := v - ContinuousLinearMap.adjoint (B m) (δ a)
  have hu (m : ℕ) (i : ι) : u m i = f i - entry (B m) a i := by
    change f i - entry (ContinuousLinearMap.adjoint (B m)) i a = _
    rw [adj_entry]
  have hno (m : ℕ) (i : ι) (hn : ¬ S i) : u m i = 0 := by
    rw [hu, entry, hzero m i hn]
    simp [f, hn]
  have hn : Tendsto (fun m => ‖u m‖) atTop (𝓝 0) := by
    apply norm_tends_to_zero r
    · intro i
      by_cases hi : S i
      · have hconst : Tendsto (fun _ : ℕ => r i) atTop (𝓝 (r i)) := tendsto_const_nhds
        simpa only [hu, f, ite_eq_left hi, sub_self] using hconst.sub (hl i hi)
      · simp only [fun m => hno m i hi]
        exact tendsto_const_nhds
    · intro m i
      by_cases hi : S i
      · rw [hu]
        have h : |r i - entry (B m) a i| ≤ 2 * |r i| := by
          refine (abs_sub _ _).trans ?_
          linarith [hd m i]
        have h' := pow_le_pow_left₀ (abs_nonneg _) h 2
        rw [sq_abs, mul_pow, sq_abs] at h'
        simpa only [f, ite_eq_left hi, show (2 : ℝ)^2 = 4 by norm_num] using h'
      · rw [hno m i hi, zero_pow (by decide : (2 : ℕ) ≠ 0)]
        positivity
  have hv (m : ℕ) : inner ℝ v (w m) = inner ℝ r (w m) := by
    rw [inner_tsum, inner_tsum]
    apply tsum_congr
    intro i
    by_cases hi : S i
    · simp [v, f, hi]
    · rw [hs m i hi, mul_zero, mul_zero]
  have hvu : Tendsto (fun m => inner ℝ (u m) (w m)) atTop (𝓝 0) :=
    squeeze_zero_norm (fun m => (norm_inner_le_norm _ _).trans
      (mul_le_of_le_one_right (norm_nonneg _) (hw m))) hn
  have hb' : Tendsto (fun m => B m (w m) a) atTop (𝓝 0) :=
    squeeze_zero_norm (fun m => lp.norm_apply_le_norm (by norm_num) (B m (w m)) a) hb
  rw [← add_zero (0 : ℝ)]
  refine (hvu.add hb').congr (fun m => ?_)
  unfold u
  rw [inner_sub_left, ContinuousLinearMap.adjoint_inner_left, δ_inner, hv, sub_add_cancel]

end HTOrbit.V
