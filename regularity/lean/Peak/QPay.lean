import Peak.QScale
import Peak.CJacSmall
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Integrated bound inside the coincidence neighborhood. -/
noncomputable section
namespace Peak.Q
open Metric MeasureTheory Filter
open scoped Topology
variable {d : Shape} {n : ℕ}

lemma pay_integral {C : ℝ} {g h : D d} (cg : ctrl C g) (ch : ctrl C h) (t : ℝ) :
    Integrable (pay g h t) volume ∧
    (∫ y, pay g h t y) = ∫ y in {y : E d | dist (g y) (h y) ≤ t},
      ‖fderiv ℝ (g : E d → E d) y - fderiv ℝ (h : E d → E d) y‖ := by
  let F := fun y => ‖fderiv ℝ (g : E d → E d) y - fderiv ℝ (h : E d → E d) y‖
  have h1 : 1 ≤ d.d + 1 := by omega
  have hg : ContDiff ℝ 1 (g : E d → E d) := cg.1.regular.of_le (by exact_mod_cast h1)
  have hh : ContDiff ℝ 1 (h : E d → E d) := ch.1.regular.of_le (by exact_mod_cast h1)
  have hF : Integrable F volume := by
    have hcont : Continuous F :=
      ((hg.continuous_fderiv (by norm_num)).sub (hh.continuous_fderiv (by norm_num))).norm
    apply hcont.integrable_of_hasCompactSupport
    apply HasCompactSupport.intro (isCompact_closedBall (0 : E d) C)
    intro y hy
    have he : (g : E d → E d) =ᶠ[𝓝 y] (h : E d → E d) :=
      (isClosed_closedBall.isOpen_compl.eventually_mem hy).mono
        (fun w hw => (cg.1.supp w hw).trans (ch.1.supp w hw).symm)
    simp only [F, he.fderiv_eq, sub_self, norm_zero]
  let S := {y : E d | dist (g y) (h y) ≤ t}
  have hS : MeasurableSet S :=
    measurableSet_le (hg.continuous.dist hh.continuous).measurable measurable_const
  have he : pay g h t = S.indicator F := by
    funext y
    simp [pay, S, Set.indicator, F]
  rw [he]
  exact ⟨hF.indicator hS, integral_indicator hS⟩

lemma compact_integral {C : ℝ} {g h : D d} (cg : ctrl C g) (ch : ctrl C h)
    {t R b η : ℝ} (f : Scalar d) (hb : 0 ≤ b)
    (h0 : ∀ y, R < ‖y‖ → f y = 0)
    (e : ∀ y, |f y| ≤ b * (η + pay g h t y)) :
    |∫ y, f y| ≤ b * (volume.real (closedBall (0 : E d) R) * η +
      ∫ y in {y : E d | dist (g y) (h y) ≤ t},
        ‖fderiv ℝ (g : E d → E d) y - fderiv ℝ (h : E d → E d) y‖) := by
  obtain ⟨hv, hp⟩ := pay_integral cg ch t
  let S := closedBall (0 : E d) R
  have hz : ∀ y ∉ S, f y = 0 := fun y hy => h0 y (by simpa [S, mem_closedBall] using hy)
  have he : Integrable (fun _ : E d => η) (volume.restrict S) :=
    integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne
  have hw : Integrable (pay g h t) (volume.restrict S) := hv.integrableOn
  have hg : Integrable (fun y => b * (η + pay g h t y)) (volume.restrict S) :=
    (he.add hw).const_mul b
  rw [← Real.norm_eq_abs, ← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  refine le_trans (norm_integral_le_of_norm_le hg (Eventually.of_forall fun y => ?_)) ?_
  · rw [Real.norm_eq_abs]
    exact e y
  · rw [integral_const_mul, integral_add he hw, setIntegral_const, smul_eq_mul, ← hp]
    exact mul_le_mul_of_nonneg_left (add_le_add_right
      (setIntegral_le_integral hv (Eventually.of_forall (pay_nonneg _ _ _))) _) hb

end Peak.Q
