import Orbit.CDetBounds

/-! Uniform estimates and the derivative cocycle for the marked orbit coordinates. -/
namespace HTOrbit.Mx

variable {d : Shape} {a b : Maps d}

theorem actor_bound (ha : uniformD a) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ m x, ‖fderiv ℝ (a m : E d → E d) x‖ ≤ C ∧
      jac (a m) x ≤ C ∧ C⁻¹ ≤ jac (a m) x := by
  obtain ⟨l, hl, hlo⟩ := ha.det_lower
  obtain ⟨A, hA, h⟩ := ha
  obtain ⟨B, _, hb⟩ := jac_bound d A
  let C := max (A + 1) (max B l⁻¹)
  have hAC : A + 1 ≤ C := le_max_left ..
  have hBC : B ≤ C := (le_max_left ..).trans (le_max_right ..)
  have hlC : l⁻¹ ≤ C := (le_max_right ..).trans (le_max_right ..)
  have hc : C⁻¹ ≤ l := (inv_anti₀ (inv_pos.mpr hl) hlC).trans_eq (inv_inv l)
  refine ⟨C, (le_add_of_nonneg_left (zero_le_one.trans hA)).trans hAC, ?_⟩
  exact fun m x => ⟨((h m).fderiv_bound x).trans hAC,
    (hb (h m) x).trans hBC, hc.trans (hlo m x)⟩

theorem actor_lip (ha : uniformD a) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ m x y, dist (a m x) (a m y) ≤ C * dist x y ∧
      dist (fderiv ℝ (a m : E d → E d) x) (fderiv ℝ (a m : E d → E d) y) ≤
        C * dist x y := by
  obtain ⟨A, hA, h⟩ := ha
  refine ⟨A + 1, le_add_of_nonneg_left (zero_le_one.trans hA), ?_⟩
  intro m x y
  refine ⟨(h m).dist_le x y, ?_⟩
  rw [dist_eq_norm]
  exact ((h m).fderiv_lip x y).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) dist_nonneg)

theorem actor_cont (ha : uniformD a) (m : ℕ) : Continuous (a m : E d → E d) := by
  obtain ⟨_, _, h⟩ := ha
  exact (h m).1.regular.continuous

theorem actor_cont_diff (ha : uniformD a) (m : ℕ) :
    Continuous (fderiv ℝ (a m : E d → E d)) := by
  obtain ⟨_, _, h⟩ := ha
  exact (h m).1.regular.continuous_fderiv (by simp)

theorem actor_mul (ha : uniformD a) (hb : uniformD b) (m : ℕ) (x : E d) :
    fderiv ℝ ((a*b) m : E d → E d) x =
      fderiv ℝ (a m : E d → E d) (b m x) * fderiv ℝ (b m : E d → E d) x := by
  obtain ⟨_, _, h⟩ := ha
  obtain ⟨_, _, g⟩ := hb
  exact fderiv_comp x ((h m).1.regular.differentiable (by simp) _)
    ((g m).1.regular.differentiable (by simp) _)

end HTOrbit.Mx
