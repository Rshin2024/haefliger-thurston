import Gap.WScalar
import Gap.MJac
import Mathlib.Analysis.Calculus.Deriv.Comp

/-! The Euclidean inverse half-Jacobian of the product chart factors into
the one-dimensional weights inside the ball of agreement. -/

noncomputable section
namespace Gap.W
open Critical.Spectral Filter
open scoped Topology

variable {n : ℕ}

private theorem det_coordinates (T : E n →L[ℝ] E n) (w : X n)
    (h : ∀ v i, T v i = w i * v i) :
    T.det = ∏ i, w i := by
  let b := PiLp.basisFun 2 ℝ (Fin n)
  have hm : LinearMap.toMatrix b b T.toLinearMap = Matrix.diagonal w := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    change T (b j) i = _
    rw [h, Matrix.diagonal_apply]
    simp only [b, PiLp.basisFun_apply, PiLp.single_apply]
    split <;> simp
  change T.toLinearMap.det = _
  rw [← LinearMap.det_toMatrix b, hm, Matrix.det_diagonal]

private theorem product_det (φ : Fin n → ℝ → ℝ) (y : E n) (w : X n)
    (h : ∀ i, HasDerivAt (φ i) (w i) (y i)) :
    (fderiv ℝ (fun x : E n => WithLp.toLp 2 (fun i => φ i (x i))) y).det =
      ∏ i, w i := by
  let π : Fin n → E n →L[ℝ] ℝ := fun i => PiLp.proj 2 (fun _ : Fin n => ℝ) i
  let T : E n →L[ℝ] X n := ContinuousLinearMap.pi (fun i => w i • π i)
  have hp : HasFDerivAt (fun x : E n => fun i => φ i (x i)) T y := by
    apply hasFDerivAt_pi.mpr
    intro i
    exact (h i).comp_hasFDerivAt y (π i).hasFDerivAt
  let U : X n →L[ℝ] E n :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm.toContinuousLinearMap
  have hh : HasFDerivAt (fun x : E n => WithLp.toLp 2 (fun i => φ i (x i))) (U.comp T) y :=
    U.hasFDerivAt.comp y hp
  rw [hh.fderiv]
  exact det_coordinates (U.comp T) w (fun _ _ => rfl)

theorem jac_prod {n : ℕ} {δ : ℝ} (hδ : δ ≤ 1/16) (A : Fin n → Mat ℝ)
    (ha : ∀ i, (A i).Near δ) (hd : ∀ i, (A i).det = 1)
    (g : E n ≃ₜ E n) (hg : ∀ y : E n, ‖y‖ ≤ 3 → g.symm y = xy A y)
    (y : E n) (hy : ‖y‖ ≤ 9/4) :
    invHalfJac g y = ∏ j, |safeDen ((A j).den (y j))|⁻¹ := by
  have hcoord (v : E n) (hv : ‖v‖ ≤ 3) (i : Fin n) : |v i| ≤ 3 := by
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le v i).trans hv
  have hloc : ⇑g.symm =ᶠ[𝓝 y]
      (fun x : E n => WithLp.toLp 2 (fun i => (A i).mob (x i))) := by
    have ho : ∀ᶠ v in 𝓝 y, ‖v‖ < 3 :=
      continuous_norm.continuousAt.eventually (gt_mem_nhds (by linarith))
    filter_upwards [ho] with v hv
    rw [hg v hv.le]
    apply PiLp.ext
    intro i
    exact raw_eq (ha i) hδ (hcoord v hv.le i)
  let w := fun i : Fin n => |safeDen ((A i).den (y i))|⁻¹
  have hw (i : Fin n) : HasDerivAt (A i).mob (w i ^ 2) (y i) := by
    have hi := hcoord y (by linarith) i
    have hp := den_pos (ha i) hδ hi
    unfold w
    rw [safe_eq (ha i) hδ hi, abs_of_pos hp, inv_pow]
    exact mob_deriv (hd i) hp.ne'
  have hn : 0 ≤ ∏ i, w i := Finset.prod_nonneg fun _ _ => inv_nonneg.mpr (abs_nonneg _)
  rw [invHalfJac, hloc.fderiv_eq, product_det (fun i => (A i).mob) y (fun i => w i ^ 2) hw,
      Finset.prod_pow, abs_of_nonneg (sq_nonneg _), Real.sqrt_sq hn]

end Gap.W
