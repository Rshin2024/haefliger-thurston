import Peak.CSeparateInterface
import Peak.RMatrixCore
import Peak.CGroup

/-! Uniform actor controls for the separation estimate. -/
namespace Peak
open Filter Metric

variable {d : Shape}

private theorem ctrl.displacement_dist {f : D d} {A : ℝ} (hf : ctrl A f) (x : E d) :
    dist (f x) x ≤ A := by
  rw [dist_eq_norm]
  exact (hf.1.size x).value

theorem uniformD.separation_controls {C : ℕ → ℝ} {g h : Maps d}
    (hg : uniformD g) (hh : uniformD h) (hC : Tendsto C atTop atTop) :
    ∀ᶠ m in atTop, ∀ x : E d,
      MatOK (C m) (fderiv ℝ (g m : E d → E d) x) ∧
      MatOK (C m) (fderiv ℝ (h m : E d → E d) x) ∧
      dist (g m x) (h m x) ≤ C m := by
  obtain ⟨A,hA,ha⟩ := hg
  obtain ⟨B,hB,hb⟩ := hh
  filter_upwards [hC.eventually (eventually_ge_atTop (A+B))] with m hm x
  have h₁ : A ≤ C m := (le_add_of_nonneg_right (zero_le_one.trans hB)).trans hm
  have h₂ : B ≤ C m := (le_add_of_nonneg_left (zero_le_one.trans hA)).trans hm
  have ua : ctrl (C m) (g m) := ⟨(ha m).1.mono h₁ h₁,(ha m).2.mono h₁ h₁⟩
  have ub : ctrl (C m) (h m) := ⟨(hb m).1.mono h₂ h₂,(hb m).2.mono h₂ h₂⟩
  refine ⟨ua.matOK x, ub.matOK x, (dist_triangle _ x _).trans ?_⟩
  rw [dist_comm x (h m x)]
  exact (add_le_add ((ha m).displacement_dist x) ((hb m).displacement_dist x)).trans hm

theorem uniformD.pullback_ball {g : Maps d} (hg : uniformD g) (y : E d) (r : ℝ) :
    ∃ R : ℝ, ∀ m x, g m x ∈ closedBall y r → x ∈ closedBall 0 R := by
  obtain ⟨A,_,ha⟩ := hg
  refine ⟨A + (r + dist y 0), ?_⟩
  intro m x hx
  apply mem_closedBall.mpr
  refine (dist_triangle _ (g m x) _).trans (add_le_add ?_ ?_)
  · rw [dist_comm]
    exact (ha m).displacement_dist x
  · exact (dist_triangle _ y _).trans (add_le_add (mem_closedBall.mp hx) le_rfl)

end Peak
