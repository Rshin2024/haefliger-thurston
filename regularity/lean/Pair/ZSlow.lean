import Pair.ZLip

/-! Uniform decay of the spatial Lipschitz cost relative to each frequency band. -/
noncomputable section
namespace HTPair
open Filter
open scoped Topology

private lemma z_relative_scale (n k : ℕ) :
    wh n ^ 8 + band n k / ((n : ℝ) + 1) ≤
      ((wh n)⁻¹ ^ 2 + ((n : ℝ) + 1)⁻¹) * band n k := by
  have hn : 0 < wh n := by unfold wh; positivity
  rw [add_mul, div_eq_inv_mul]
  apply add_le_add_left
  calc
    wh n ^ 8 ≤ wh n ^ 8 * wh k :=
      le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
    _ = (wh n)⁻¹ ^ 2 * band n k := by
      rw [band, inv_pow, show (10 : ℕ) = 2+8 from rfl, pow_add, mul_assoc,
        inv_mul_cancel_left₀ (pow_pos hn 2).ne']

private lemma z_rate_zero {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) (B : ℝ) :
    Tendsto (fun m => B * ((wh (N m))⁻¹ ^ 2 + ((N m : ℝ) + 1)⁻¹)) atTop (𝓝 0) := by
  have hw : Tendsto (fun m => wh (N m)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).comp hN
  have hn : Tendsto (fun m => (N m : ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (f := fun m => (N m : ℝ))
      (fun _ => le_add_of_nonneg_right zero_le_one)
      (tendsto_natCast_atTop_atTop.comp hN)
  simpa only [Pi.inv_apply, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero, mul_zero] using
    ((hw.inv_tendsto_atTop.pow 2).add hn.inv_tendsto_atTop).const_mul B

/-- Masks given by uniformly controlled finite features vary slowly compared
with the corresponding band, uniformly over the terminal frequency. -/
theorem z_slow {d : Shape} {C L : ℝ} {x : E d} {r β a : ℝ} {N : ℕ → ℕ}
    {G : ∀ m, Grid d (N m)} {J : ℕ} {W : ℕ → Mask d} (hC : 1 ≤ C) (hL : 1 ≤ L)
    (hN : Tendsto N atTop atTop) (hG : ∀ m, GridData x r β a L (G m))
    (hW : ∀ m, Form (G m) C J (W m)) : ZSlow N W := by
  obtain ⟨B, hB, hb⟩ := z_lip (d := d) hC hL
  refine ⟨⟨C, hC, fun m k _ => (hW m).bound k⟩, _, z_rate_zero hN B, ?_⟩
  intro m k _ y z q
  apply (hb (hG m) (hW m) k y z q).trans
  rw [mul_assoc B _ (band _ _)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (z_relative_scale _ _) hB) dist_nonneg

end HTPair
