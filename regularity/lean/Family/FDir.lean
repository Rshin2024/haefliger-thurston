import Family.Base
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-! Directional differentiation of the scalar displacement. -/
noncomputable section
namespace HTFamily.F

variable {d : ℕ} [NeZero d]

def dir (u : Scalar d) (θ : E d) : Scalar d := fun y => fderiv ℝ u y θ

theorem dir_smooth {d : ℕ} [NeZero d] {u : Scalar d}
    (hu : ContDiff ℝ (d+1) u) (θ : E d) :
    ContDiff ℝ d (dir u θ) := by
  have hd : ContDiff ℝ d (fderiv ℝ u) := hu.fderiv_right (by norm_cast)
  exact hd.clm_apply contDiff_const

theorem iteratedFDeriv_dir {d : ℕ} [NeZero d] {u : Scalar d}
    (hu : ContDiff ℝ (d+1) u) (θ : E d)
    {j : ℕ} (hj : j ≤ d) (y : E d) (h : Fin j → E d) :
    iteratedFDeriv ℝ j (dir u θ) y h =
      iteratedFDeriv ℝ (j+1) u y (Fin.snoc h θ) := by
  have hd : ContDiff ℝ d (fderiv ℝ u) := hu.fderiv_right (by norm_cast)
  rw [iteratedFDeriv_succ_apply_right, Fin.init_snoc, Fin.snoc_last]
  exact iteratedFDeriv_clm_apply_const_apply hd (by exact_mod_cast hj)

theorem norm_iteratedFDeriv_dir_le {d : ℕ} [NeZero d] {u : Scalar d}
    (hu : ContDiff ℝ (d+1) u)
    {θ : E d} (hθ : ‖θ‖ = 1) {j : ℕ} (hj : j ≤ d) (y : E d) :
    ‖iteratedFDeriv ℝ j (dir u θ) y‖ ≤ ‖iteratedFDeriv ℝ (j+1) u y‖ := by
  have hd : ContDiff ℝ d (fderiv ℝ u) := hu.fderiv_right (by norm_cast)
  have h := norm_iteratedFDeriv_clm_apply_const (c := θ) (n := j) (x := y)
    hd.contDiffAt (by exact_mod_cast hj)
  rwa [hθ, one_mul, norm_iteratedFDeriv_fderiv] at h

end HTFamily.F
