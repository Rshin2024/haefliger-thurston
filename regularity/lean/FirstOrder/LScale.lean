import FirstOrder.LTemplateData
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Moving a fixed C¹ isotopy to an arbitrary reserve ball

Only the spatial input is dilated. In the product norm the derivative
of this change of variables costs at most 4/r for 0 < r ≤ 4. The outer
factor r cancels this cost, including for an arbitrarily small reserve.
-/

noncomputable section
namespace HTFirst.Local
open FiniteTransport Metric
open scoped ContDiff

variable {n : ℕ} {K : ℝ}

private def normalizeInput (c : E n) (r : ℝ) (p : ℝ × E n) : ℝ × E n :=
  (p.1, r⁻¹ • (p.2 - c))

private def normalizeLinear (n : ℕ) (r : ℝ) : (ℝ × E n) →L[ℝ] (ℝ × E n) :=
  (ContinuousLinearMap.fst ℝ ℝ (E n)).prod
    (r⁻¹ • ContinuousLinearMap.snd ℝ ℝ (E n))

private lemma normalize_deriv (c : E n) (r : ℝ) (p : ℝ × E n) :
    HasFDerivAt (normalizeInput c r) (normalizeLinear n r) p :=
  hasFDerivAt_fst.prodMk ((hasFDerivAt_snd.sub_const c).const_smul r⁻¹)

private lemma normalize_bound (n : ℕ) {r : ℝ} (hr : 0 < r) (h4 : r ≤ 4) :
    ‖normalizeLinear n r‖ ≤ 4 / r := by
  have h₁ : 1 ≤ 4 / r := (le_div_iff₀ hr).mpr (by simpa using h4)
  have h₂ : r⁻¹ ≤ 4 / r := by
    rw [← one_div]
    exact div_le_div_of_nonneg_right (by norm_num) hr.le
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro p
  change ‖(p.1, r⁻¹ • p.2)‖ ≤ _
  rw [Prod.norm_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
  refine max_le ?_ (mul_le_mul h₂ (norm_snd_le p) (norm_nonneg _) (by positivity))
  exact (norm_fst_le p).trans (le_mul_of_one_le_left (norm_nonneg _) h₁)

private def scaledHat (H : Hat n K) (c v : E n) (r a : ℝ) : Field n :=
  (a-1) • (r • (H.f (r⁻¹ • v) ∘ normalizeInput c r))

private lemma scaled_regular (H : Hat n K) (c v : E n) (r a : ℝ) :
    ContDiff ℝ 1 (scaledHat H c v r a) := by
  have h : ContDiff ℝ 1 (normalizeInput c r) :=
    contDiff_fst.prodMk ((contDiff_snd.sub contDiff_const).const_smul r⁻¹)
  exact (((H.regular _).comp h).const_smul r).const_smul (a-1)

private lemma scaled_bound (H : Hat n K) (hK : 1 ≤ K) (c v : E n) (r a : ℝ)
    (hr : 0 < r) (h4 : r ≤ 4) (hv : ‖v‖ ≤ r/4) :
    Jets (scaledHat H c v r a) (4*K * |a-1|) := by
  have hK₀ := zero_lt_one.trans_le hK
  have hv' : ‖r⁻¹ • v‖ ≤ 1/4 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), inv_mul_le_iff₀ hr]
    exact hv.trans_eq (by ring)
  intro p
  obtain ⟨hy, hd⟩ := H.bound _ hv' (normalizeInput c r p)
  constructor
  · change ‖(a-1) • (r • H.f (r⁻¹ • v) (normalizeInput c r p))‖ ≤ _
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg hr.le]
    exact (mul_le_mul_of_nonneg_left
      (mul_le_mul h4 hy (norm_nonneg _) (by norm_num)) (abs_nonneg _)).trans_eq (by ring)
  · have hf := ((H.regular (r⁻¹ • v)).differentiable (by simp)
      (normalizeInput c r p)).hasFDerivAt
    have hcomp := ((hf.comp p (normalize_deriv c r p)).const_smul r).const_smul (a-1)
    rw [scaledHat, hcomp.fderiv, norm_smul, norm_smul, Real.norm_eq_abs,
      Real.norm_of_nonneg hr.le]
    have hbound := (ContinuousLinearMap.opNorm_comp_le
      (fderiv ℝ (H.f (r⁻¹ • v)) (normalizeInput c r p)) (normalizeLinear n r)).trans
      (mul_le_mul hd (normalize_bound n hr h4) (norm_nonneg _) hK₀.le)
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hbound hr.le) (abs_nonneg _)).trans_eq ?_
    rw [show r * (K * (4/r)) = 4*K from by
      rw [mul_left_comm, mul_div_cancel₀ 4 hr.ne', mul_comm], mul_comm]

/-- A fixed unit hat supplies every translated, rescaled homothety template.
The joint value and derivative bounds are independent of the lower radius. -/
theorem scale_hat {n : ℕ} {K : ℝ} (hK : 1 ≤ K) (H : Hat n K) :
    Nonempty (Template n (4*K)) := by
  refine ⟨⟨scaledHat H, fun c v r a _ => scaled_regular H c v r a,
    scaled_bound H hK, ?_, ?_, ?_⟩⟩
  · intro c v r a hr t x hx
    have h : r⁻¹ • (x - c) ∉ closedBall (0 : E n) 1 := by
      rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le),
        inv_mul_le_iff₀ hr, mul_one, ← dist_eq_norm]
      exact hx
    change (a-1) • (r • H.f (r⁻¹ • v) (t,r⁻¹ • (x-c))) = _
    rw [H.off _ _ _ h, smul_zero, smul_zero]
  · intro c v r a _ x
    change (a-1) • (r • H.f (r⁻¹ • v) (0,r⁻¹ • (x-c))) = _
    rw [H.start, smul_zero, smul_zero]
  · intro c v r a hr x hx
    have h : r⁻¹ • (x - c) ∈ closedBall (0 : E n) (1/2) := by
      rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le),
        inv_mul_le_iff₀ hr, ← dist_eq_norm]
      exact (mem_closedBall.mp hx).trans_eq (by ring)
    change x + (a-1) • (r • H.f (r⁻¹ • v) (1,r⁻¹ • (x-c))) = _
    rw [H.inner _ _ h, smul_sub, smul_inv_smul₀ hr.ne', smul_inv_smul₀ hr.ne',
      ← sub_add_eq_sub_sub, sub_smul, one_smul]
    abel

end HTFirst.Local
