import Family.CDetBounds
import Family.CJet
import Family.CLogOuter

/-! Uniform bounds for all derivatives of the log Jacobian through order d. -/

noncomputable section
namespace HTFamily

theorem uniformD.log_bound {d : ℕ} [NeZero d] {g : Maps d} (hg : uniformD g) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ n (x : E d) (j : ℕ), j ≤ d →
      ‖iteratedFDeriv ℝ j (fun y => Real.log |jac (g n) y|) x‖ ≤ M := by
  obtain ⟨a, ha, hlow⟩ := hg.det_lower
  obtain ⟨C, hC, hc⟩ := hg
  obtain ⟨M, hM, hb⟩ := logDet_bound d a (C + 1) ha
  let S := {A : Matrix d | 0 < A.det}
  have ho : IsOpen S := isOpen_lt continuous_const ContinuousLinearMap.continuous_det
  have hlog : ContDiffOn ℝ d logDet S := by
    intro A hA
    exact (logDet_regular (A := A) hA).contDiffWithinAt
  refine ⟨max 1 ((d.factorial : ℝ) * M * C ^ d), le_max_left .., ?_⟩
  intro n x j hj
  let F := fderiv ℝ (g n : E d → E d)
  have hF : ContDiff ℝ d F := (hc n).1.regular.fderiv_right (by simp)
  have hs : Set.range F ⊆ S := by
    rintro _ ⟨y, rfl⟩
    exact (hc n).det_pos y
  have hout (i : ℕ) (hi : i ≤ j) :
      ‖iteratedFDerivWithin ℝ i logDet S (F x)‖ ≤ M := by
    rw [iteratedFDerivWithin_of_isOpen i ho (hs (Set.mem_range_self x))]
    exact hb (F x) ((hc n).fderiv_bound x) (hlow n x) i (hi.trans hj)
  have hin (i : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) :
      ‖iteratedFDeriv ℝ i F x‖ ≤ C ^ i :=
    (small_deriv_jet (hc n).1 x i hi (hij.trans hj)).trans
      (le_self_pow₀ hC (Nat.ne_of_gt hi))
  change ‖iteratedFDeriv ℝ j (logDet ∘ F) x‖ ≤ _
  apply (norm_iteratedFDeriv_comp_le' (n := j) hs ho.uniqueDiffOn hlog hF
    (by exact_mod_cast hj) x hout hin).trans
  have hfac : (j.factorial : ℝ) ≤ d.factorial := by exact_mod_cast Nat.factorial_le hj
  exact (mul_le_mul (mul_le_mul_of_nonneg_right hfac (zero_le_one.trans hM))
    (pow_le_pow_right₀ hC hj) (by positivity) (by positivity)).trans (le_max_right ..)

end HTFamily
