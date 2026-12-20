import Orbit.SBase

/-! Uniform angular and length bounds for the rectangular grid. -/
noncomputable section
namespace HTOrbit.S

variable {d : Shape}

private theorem grid_norm {m : ℕ} (v : Sample d m) :
    ‖∑ j : I d, ((v j).val / (m : ℝ)) • basis j‖ ≤ (d.n : ℝ) := by
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : I d, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro j _
      have hj : ((v j).val : ℝ) ≤ (m : ℝ) := by exact_mod_cast (v j).isLt.le
      simpa [basis, norm_smul, Real.norm_of_nonneg (div_nonneg (Nat.cast_nonneg _)
        (Nat.cast_nonneg m))] using div_le_one_of_le₀ hj (Nat.cast_nonneg m)
    _ = (d.n : ℝ) := by simp [I]

private theorem direction_near {w : E d} {i : I d} {t : ℝ}
    (ht : t ≤ 1/2) (hw : ‖w - (3/2 : ℝ) • basis i‖ ≤ t) :
    1 ≤ ‖w‖ ∧ ‖w‖ ≤ 2 ∧ ‖dir w - basis i‖ ≤ 2*t := by
  have hb : ‖basis i‖ = 1 := by simp [basis]
  have ha := (abs_norm_sub_norm_le w ((3/2 : ℝ) • basis i)).trans hw
  rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3/2), hb, mul_one] at ha
  have hl : 1 ≤ ‖w‖ := by linarith only [ht, (abs_le.mp ha).1]
  have hp : 0 < ‖w‖ := zero_lt_one.trans_le hl
  refine ⟨hl, by linarith only [ht, (abs_le.mp ha).2], ?_⟩
  have eq : dir w - basis i = ‖w‖⁻¹ • (w - ‖w‖ • basis i) := by
    rw [dir, smul_sub, smul_smul, inv_mul_cancel₀ hp.ne', one_smul]
  rw [eq, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ ‖w‖⁻¹)]
  refine (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hl)).trans ?_
  have hd := dist_triangle w ((3/2 : ℝ) • basis i) (‖w‖ • basis i)
  rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, ← sub_smul, norm_smul, hb, mul_one,
    Real.norm_eq_abs, abs_sub_comm] at hd
  linarith only [hd, hw, ha]

theorem vector_grid (d : Shape) {δ η : ℝ} (hd : 0 < δ)
    (hsmall : δ * (d.n:ℝ) ≤ 1/2) (hclose : 2*(δ * (d.n:ℝ)) ≤ η)
    (m : ℕ) (i : I d) (v : Sample d m) :
    1 ≤ ‖vec δ i v‖ ∧ ‖vec δ i v‖ ≤ 2 ∧ ‖dir (vec δ i v) - basis i‖ ≤ η := by
  have hw : ‖vec δ i v - (3/2 : ℝ) • basis i‖ ≤ δ * (d.n:ℝ) := by
    rw [vec, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hd.le]
    exact mul_le_mul_of_nonneg_left (grid_norm v) hd.le
  obtain ⟨hl,hu,hs⟩ := direction_near hsmall hw
  exact ⟨hl,hu,hs.trans hclose⟩

theorem vector_exists (d : Shape) {η : ℝ} (he : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ (m : ℕ) (i : I d) (v : Sample d m),
      1 ≤ ‖vec δ i v‖ ∧ ‖vec δ i v‖ ≤ 2 ∧ ‖dir (vec δ i v) - basis i‖ ≤ η := by
  have hn : 0 < (d.n : ℝ) := by exact_mod_cast d.hn
  let t := min (1/2 : ℝ) (η/2)
  have ht : 0 < t := lt_min (by norm_num) (half_pos he)
  let δ := min 1 (t / (d.n : ℝ))
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos ht hn)
  have hδt : δ * (d.n:ℝ) ≤ t := (le_div_iff₀ hn).mp (min_le_right ..)
  exact ⟨δ,hδ,min_le_left ..,vector_grid d hδ (hδt.trans (min_le_left ..))
    (by linarith only [hδt, show t ≤ η/2 from min_le_right ..])⟩

end HTOrbit.S
