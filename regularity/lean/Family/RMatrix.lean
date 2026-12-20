import Family.RMatrixCore
import Family.RMatrixDefs

/-! Unit pairing and uniform Lipschitz bounds for both polarization vectors. -/
noncomputable section
namespace HTFamily
variable {d : ℕ}

private theorem r_dual_norm {q : E d} (hq : q ≠ 0) : ‖dual q‖ = ‖q‖⁻¹ := by
  have hp : 0 < ‖q‖ := norm_pos_iff.mpr hq
  rw [dual, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ (‖q‖ ^ 2)⁻¹)]
  field_simp

private theorem r_dual_dist {q p : E d} (hq : q ≠ 0) (hp : p ≠ 0) :
    dist (dual q) (dual p) = (‖q‖⁻¹ * ‖p‖⁻¹) * dist q p := by
  simpa only [dual, one_div, inv_pow, one_pow, mul_inv] using
    dist_div_norm_sq_smul hq hp 1

private theorem r_apply_dist_le (A B : Matrix d) (v w : E d) :
    dist (A v) (B w) ≤ ‖A‖ * dist v w + ‖A-B‖ * ‖w‖ := by
  refine (dist_triangle (A v) (A w) (B w)).trans (add_le_add ?_ ?_)
  · rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    exact A.le_opNorm _
  · rw [dist_eq_norm, ← sub_apply]
    exact (A-B).le_opNorm w

variable [NeZero d]

theorem rQ_lower {C : ℝ} {b : D d} (hb : ctrl C b) {θ : E d}
    (hθ : ‖θ‖ = 1) (x : E d) :
    rQ b θ x ≠ 0 ∧ ‖rQ b θ x‖⁻¹ ≤ C + 1 := by
  have hlo : 1 ≤ (C + 1) * ‖rQ b θ x‖ := by
    simpa only [hθ, rQ] using hb.trans_lower x θ
  have hn : rQ b θ x ≠ 0 := by
    intro h
    norm_num [h] at hlo
  exact ⟨hn, (inv_le_iff_one_le_mul₀ (norm_pos_iff.mpr hn)).mpr hlo⟩

theorem r_inner_R {b : Maps d} (hb : uniformD b) (n : ℕ) {θ : E d}
    (hθ : ‖θ‖ = 1) (y : E d) :
    inner ℝ (rQ (b n) θ y) (rR (b n) θ y) = 1 := by
  obtain ⟨_, _, h⟩ := hb
  have hq := (rQ_lower (h n) hθ y).1
  rw [rR, dual, real_inner_smul_right, real_inner_self_eq_norm_sq]
  exact inv_mul_cancel₀ (pow_ne_zero _ (norm_ne_zero_iff.mpr hq))

theorem r_inner_T {a h : Maps d} (ha : uniformD a) (hh : uniformD h)
    (n : ℕ) {θ : E d} (hθ : ‖θ‖ = 1) (y : E d) :
    inner ℝ (rQ ((a*h⁻¹) n) θ y) (rT (a n) (h n) θ y) = 1 := by
  obtain ⟨_, _, hb⟩ := ha.mul hh.inv
  obtain ⟨_, _, hc⟩ := hh
  have he := r_trans_fderiv_mul (hb n) (hc n) ((h n)⁻¹ y) θ
  rw [show (h n) ((h n)⁻¹ y) = y from (h n).apply_symm_apply y,
    show (a*h⁻¹) n * h n = a n by simp] at he
  rw [rT, ← r_trans_inner]
  exact (congrArg (fun v => inner ℝ v (rR (a n) θ ((h n)⁻¹ y))) he).trans
    (r_inner_R ha n hθ _)

theorem rR_bounds {b : Maps d} (hb : uniformD b) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (n : ℕ) (θ : E d), ‖θ‖ = 1 → ∀ (y z : E d),
      ‖rR (b n) θ y‖ ≤ C ∧
      dist (rR (b n) θ y) (rR (b n) θ z) ≤ C * dist y z := by
  obtain ⟨A, hA, hc⟩ := hb
  have hA1 : 1 ≤ A + 1 := by linarith
  refine ⟨max (A+1) ((A+1)^2 * A), hA1.trans (le_max_left _ _), ?_⟩
  intro n θ hθ y z
  obtain ⟨hy, hiy⟩ := rQ_lower (hc n) hθ y
  obtain ⟨hz, hiz⟩ := rQ_lower (hc n) hθ z
  constructor
  · rw [rR, r_dual_norm hy]
    exact hiy.trans (le_max_left _ _)
  · have hd : dist (rQ (b n) θ y) (rQ (b n) θ z) ≤ A * dist y z := by
      refine (r_trans_dist_le _ _ θ).trans ?_
      rw [hθ, mul_one]
      exact (hc n).fderiv_lip y z
    have hi : ‖rQ (b n) θ y‖⁻¹ * ‖rQ (b n) θ z‖⁻¹ ≤ (A+1)^2 := by
      rw [sq]
      exact mul_le_mul hiy hiz (by positivity) (by linarith)
    rw [rR, rR, r_dual_dist hy hz]
    refine (mul_le_mul hi hd dist_nonneg (sq_nonneg _)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg

theorem rT_bounds {a h : Maps d} (ha : uniformD a) (hh : uniformD h) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (n : ℕ) (θ : E d), ‖θ‖ = 1 → ∀ (y z : E d),
      ‖rT (a n) (h n) θ y‖ ≤ C ∧
      dist (rT (a n) (h n) θ y) (rT (a n) (h n) θ z) ≤ C * dist y z := by
  obtain ⟨A, hA, ha'⟩ := rR_bounds ha
  obtain ⟨B, hB, hc⟩ := hh
  have hA0 : 0 ≤ A := zero_le_one.trans hA
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  have hB1 : 1 ≤ B + 1 := by linarith
  let K := (B+1)*A + B*A
  refine ⟨max ((B+1)*A) (K*(B+1)), (one_le_mul_of_one_le_of_one_le hB1 hA).trans
    (le_max_left _ _), ?_⟩
  intro n θ hθ y z
  let x := (h n)⁻¹ y
  let w := (h n)⁻¹ z
  obtain ⟨hx, hxw⟩ := ha' n θ hθ x w
  have hw := (ha' n θ hθ w x).1
  constructor
  · unfold rT
    refine ((fderiv ℝ (h n : E d → E d) x).le_opNorm (rR (a n) θ x)).trans ?_
    exact (mul_le_mul ((hc n).fderiv_bound x) hx (norm_nonneg _) (by linarith)).trans
      (le_max_left _ _)
  · unfold rT
    refine (r_apply_dist_le _ _ _ _).trans ?_
    calc
      _ ≤ (B+1) * (A * dist x w) + (B * dist x w) * A :=
        add_le_add
          (mul_le_mul ((hc n).fderiv_bound x) hxw dist_nonneg (by linarith))
          (mul_le_mul ((hc n).fderiv_lip x w) hw (norm_nonneg _)
            (mul_nonneg hB0 dist_nonneg))
      _ = K * dist x w := by unfold K; ring
      _ ≤ K * ((B+1) * dist y z) :=
        mul_le_mul_of_nonneg_left ((hc n).inv.dist_le y z) (by unfold K; positivity)
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg

/-- A common bound for the two fields and their Lipschitz constants, uniform
in the sample index and unit direction. -/
theorem r_matrix_bounds {a h : Maps d} (ha : uniformD a) (hh : uniformD h) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (n : ℕ) (θ : E d), ‖θ‖ = 1 → ∀ (y z : E d),
      ‖rT (a n) (h n) θ y‖ ≤ C ∧ ‖rR ((a*h⁻¹) n) θ y‖ ≤ C ∧
      dist (rT (a n) (h n) θ y) (rT (a n) (h n) θ z) ≤ C * dist y z ∧
      dist (rR ((a*h⁻¹) n) θ y) (rR ((a*h⁻¹) n) θ z) ≤ C * dist y z := by
  obtain ⟨A, hA, hT⟩ := rT_bounds ha hh
  obtain ⟨B, _, hR⟩ := rR_bounds (ha.mul hh.inv)
  refine ⟨max A B, hA.trans (le_max_left _ _), ?_⟩
  intro n θ hθ y z
  obtain ⟨hT₁, hT₂⟩ := hT n θ hθ y z
  obtain ⟨hR₁, hR₂⟩ := hR n θ hθ y z
  exact ⟨hT₁.trans (le_max_left _ _), hR₁.trans (le_max_right _ _),
    hT₂.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg),
    hR₂.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)⟩

end HTFamily
