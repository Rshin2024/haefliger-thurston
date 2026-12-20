import Peak.LData
import Peak.LJacLip

/-!
# Uniform continuity estimates for a mask template

The sup metric on the feature vector makes the constant independent of the
number of controls. We keep the separate cell and distance scales until
the final estimates, since the band-independent bound alone does not imply
slow variation relative to each individual band.
-/

noncomputable section
namespace Peak
open Filter
open scoped Topology

variable {d : Shape}

private theorem form_wh_ge (n : ℕ) : 1 ≤ wh n :=
  one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)

private theorem form_pair_dist {C a : ℝ} (ha : 0 ≤ a)
    {f g : D d} (hf : ctrl C f) (hg : ctrl C g) (x y : E d) :
    dist (min 8 (a * dist (f x) (g x))) (min 8 (a * dist (f y) (g y))) ≤
      2 * (C + 1) * a * dist x y := by
  have h := dist_dist_dist_le (f x) (g x) (f y) (g y)
  rw [Real.dist_eq] at h
  rw [Real.dist_eq]
  refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
  rw [sub_self, abs_zero, max_eq_right (abs_nonneg _), ← mul_sub, abs_mul, abs_of_nonneg ha]
  refine (mul_le_mul_of_nonneg_left
    (h.trans (add_le_add (hf.dist_le x y) (hg.dist_le x y))) ha).trans_eq ?_
  ring

/-- The two scales appearing in all coordinates of the feature vector. -/
theorem form_lip_scales (d : Shape) (C L : ℝ) (hC : 1 ≤ C) (hL : 1 ≤ L) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {n J : ℕ} {G : Grid d n} {W : Weight d},
      (∀ x y, |G.total x - G.total y| ≤ L * wh n ^ 8 * dist x y) →
      Form G C J W → ∀ k x y,
        |W k x - W k y| ≤ K * (wh n ^ 8 + band n k / ((n:ℝ)+1)) * dist x y := by
  obtain ⟨A,hA,hjac⟩ := Layer.jac_lip d C
  let K := max A (max L (2 * (C + 1)))
  have ha : A ≤ K := le_max_left _ _
  have hl : L ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hc : 2 * (C + 1) ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  have hK : 1 ≤ K := hL.trans hl
  have hK0 : 0 ≤ K := (zero_le_one.trans hA).trans ha
  refine ⟨C*K, one_le_mul_of_one_le_of_one_le hC hK, ?_⟩
  intro n J G W ht hW k x y
  obtain ⟨F,H,hF,_,hH,he⟩ := hW
  let b := band n k / ((n:ℝ)+1)
  have hb : 0 ≤ b := by unfold b band wh; positivity
  have hw : 1 ≤ wh n ^ 8 := one_le_pow₀ (form_wh_ge n)
  have hw0 : 0 ≤ wh n ^ 8 := zero_le_one.trans hw
  have hsum : 0 ≤ K * (wh n ^ 8 + b) * dist x y :=
    mul_nonneg (mul_nonneg hK0 (add_nonneg hw0 hb)) dist_nonneg
  rw [he k x, he k y]
  apply (hH _ _).trans
  rw [mul_assoc C K, mul_assoc C]
  apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans hC)
  rw [Prod.dist_eq, Prod.dist_eq]
  refine max_le ((dist_pi_le_iff hsum).mpr ?_) (max_le ((dist_pi_le_iff hsum).mpr ?_) ?_)
  · intro i
    rw [Real.dist_eq]
    have h₁ : 1 ≤ wh n ^ 8 + b := hw.trans (le_add_of_nonneg_right hb)
    exact (hjac (hF i) x y).trans
      (mul_le_mul_of_nonneg_right (ha.trans (le_mul_of_one_le_right hK0 h₁)) dist_nonneg)
  · intro p
    exact (form_pair_dist hb (hF p.1) (hF p.2) x y).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul hc (le_add_of_nonneg_left hw0) hb hK0)
        dist_nonneg)
  · rw [Real.dist_eq]
    exact (ht x y).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul hl (le_add_of_nonneg_right hb) hw0 hK0) dist_nonneg)


private theorem form_coarse_scale {n k : ℕ} (hk : k < n) :
    wh n ^ 8 + band n k / ((n:ℝ) + 1) ≤ 2 * wh n ^ 11 := by
  have hw : wh k ≤ wh n := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hk.le
  have hb : 0 ≤ band n k := by unfold band wh; positivity
  have hdiv : band n k / ((n:ℝ) + 1) ≤ band n k :=
    div_le_self hb (le_add_of_nonneg_left (Nat.cast_nonneg n))
  have hband : band n k ≤ wh n ^ 11 := by
    rw [band, show (11 : ℕ) = 10+1 from rfl, pow_succ]
    exact mul_le_mul_of_nonneg_left hw (by unfold wh; positivity)
  rw [two_mul]
  exact add_le_add (pow_le_pow_right₀ (form_wh_ge n) (by decide)) (hdiv.trans hband)

/-- A common Lipschitz estimate for all tested bands at each finite level. -/
theorem form_lip (d : Shape) (C L : ℝ) (hC : 1 ≤ C) (hL : 1 ≤ L) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {n J : ℕ} {G : Grid d n} {W : Weight d},
      (∀ x y, |G.total x - G.total y| ≤ L * wh n ^ 8 * dist x y) →
      Form G C J W → ∀ k, k < n → ∀ x y,
        |W k x - W k y| ≤ K * wh n ^ 11 * dist x y := by
  obtain ⟨K,hK,h⟩ := form_lip_scales d C L hC hL
  refine ⟨K*2, one_le_mul_of_one_le_of_one_le hK (by norm_num), ?_⟩
  intro n J G W ht hW k hk x y
  apply (h ht hW k x y).trans
  rw [mul_assoc K 2]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (form_coarse_scale hk) (zero_le_one.trans hK)) dist_nonneg


private theorem form_relative_scale (n k : ℕ) :
    wh n ^ 8 + band n k / ((n:ℝ) + 1) ≤
      ((wh n)⁻¹ ^ 2 + ((n:ℝ)+1)⁻¹) * band n k := by
  have hn : 0 < wh n := zero_lt_one.trans_le (form_wh_ge n)
  rw [add_mul, div_eq_inv_mul]
  apply add_le_add_left
  calc
    wh n ^ 8 ≤ wh n ^ 8 * wh k :=
      le_mul_of_one_le_right (by positivity) (form_wh_ge k)
    _ = (wh n)⁻¹ ^ 2 * band n k := by
      rw [band, inv_pow, show (10:ℕ) = 2+8 from rfl, pow_add, mul_assoc,
        inv_mul_cancel_left₀ (pow_pos hn 2).ne']

private theorem form_rate_zero {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) (K : ℝ) :
    Tendsto (fun m => K * ((wh (N m))⁻¹ ^ 2 + ((N m:ℝ)+1)⁻¹)) atTop (𝓝 0) := by
  have hw : Tendsto (fun m => wh (N m)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).comp hN
  have hn : Tendsto (fun m => (N m:ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (f := fun m => (N m:ℝ))
      (fun _ => le_add_of_nonneg_right zero_le_one)
      (tendsto_natCast_atTop_atTop.comp hN)
  simpa only [Pi.inv_apply, zero_pow (by decide : (2:ℕ) ≠ 0), add_zero, mul_zero] using
    ((hw.inv_tendsto_atTop.pow 2).add hn.inv_tendsto_atTop).const_mul K

/-- Relative to each individual wavelength the Lipschitz cost tends to zero,
uniformly in all bands and all eligible templates. -/
theorem form_slow {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) {G : ∀ m, Grid d (N m)}
    {C L : ℝ} {J : ℕ} {W : ℕ → Weight d} (hC : 1 ≤ C) (hL : 1 ≤ L)
    (ht : ∀ m x y, |(G m).total x - (G m).total y| ≤ L * wh (N m) ^ 8 * dist x y)
    (hf : ∀ m, Form (G m) C J (W m)) (hb : ∀ m k x, |W m k x| ≤ 1) :
    Slow N W := by
  obtain ⟨K,hK,h⟩ := form_lip_scales d C L hC hL
  refine ⟨hb, _, form_rate_zero hN K, ?_⟩
  intro m k _ x y
  apply (h (ht m) (hf m) k x y).trans
  rw [mul_assoc K _ (band _ _)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (form_relative_scale _ _) (zero_le_one.trans hK)) dist_nonneg

end Peak

