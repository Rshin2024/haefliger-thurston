import FirstOrder.AFace

/-! The parameter derivative and the value scale with the placement radius.
The inverse spatial scale cancels the output scale in the spatial derivative. -/

noncomputable section
namespace HTFirst.A
open FiniteTransport Metric

variable {n k : ℕ}

theorem scaled {P : ℝ} {x : Row n k} (h : Fit P x)
    (c : E n) (l : ℝ) (hl : 0 < l) : ∃ F, Scaled P x c l hl F := by
  obtain ⟨F,hF⟩ := h.extends_self
  let q : Joint n k → Joint n k := fun z => (z.1,l⁻¹ • (z.2 - c))
  let U : Joint n k → E n := fun z => l • F (q z)
  have dq (z v : Joint n k) :
      fderiv ℝ U z v = l • fderiv ℝ F (q z) (v.1,l⁻¹ • v.2) := by
    have hq := (hasFDerivAt_fst (𝕜 := ℝ) (p := z)).prodMk
      (((hasFDerivAt_snd (𝕜 := ℝ) (p := z)).sub_const c).const_smul l⁻¹)
    have hd := ((hF.smooth.differentiable (by simp) (q z)).hasFDerivAt.comp z hq).const_smul l
    exact DFunLike.congr_fun hd.fderiv v
  have spatial (ε : ℝ) (he : Bound x ε) (z : Joint n k) (v : E n) :
      ‖fderiv ℝ U z (0,v)‖ ≤ ε * ‖v‖ := by
    rw [dq, norm_smul, Real.norm_of_nonneg hl.le]
    refine (mul_le_mul_of_nonneg_left (hF.spatial ε he (q z) (l⁻¹ • v)) hl.le).trans ?_
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hl.le)]
    apply le_of_eq
    calc
      _ = ε * ((l * l⁻¹) * ‖v‖) := by ring
      _ = ε * ‖v‖ := by rw [mul_inv_cancel₀ hl.ne', one_mul]
  refine ⟨U, ?_, ?_, ?_, ?_, ?_, spatial⟩
  · have hq : ContDiff ℝ 1 q :=
      contDiff_fst.prodMk ((contDiff_snd.sub contDiff_const).const_smul l⁻¹)
    exact (hF.smooth.comp hq).const_smul l
  · intro a b y
    change l • F ((a.val,b.val),l⁻¹ • (y - c)) =
      c + l • x.val (rho a) (rho b) (l⁻¹ • (y - c)) - y
    rw [hF.value, smul_sub, smul_inv_smul₀ hl.ne']
    abel
  · intro z hz
    have ht : P < ‖(q z).2‖ := by
      change P < ‖l⁻¹ • (z.2 - c)‖
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hl.le), lt_inv_mul_iff₀ hl,
        ← dist_eq_norm]
      exact lt_of_not_ge (fun hle => hz (mem_closedBall.mpr hle))
    change l • F (q z) = 0
    rw [hF.off _ ht, smul_zero]
  · intro z
    change ‖l • F (q z)‖ ≤ l * P
    rw [norm_smul, Real.norm_of_nonneg hl.le]
    exact mul_le_mul_of_nonneg_left (hF.bound _) hl.le
  · intro ε he z
    let o : Δ k := stdSimplex.vertex 0
    have he' : 0 ≤ ε := (norm_nonneg _).trans (he o o 0)
    have hP : 0 ≤ P := (norm_nonneg _).trans (hF.bound 0)
    apply (fderiv ℝ U z).opNorm_le_bound (add_nonneg (mul_nonneg hl.le hP) he')
    intro v
    have hp : ‖fderiv ℝ U z (v.1,0)‖ ≤ l * P * ‖v‖ := by
      rw [dq, norm_smul, Real.norm_of_nonneg hl.le, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hl.le
      simp only [smul_zero]
      refine ((fderiv ℝ F (q z)).le_of_opNorm_le (hF.deriv (q z)) _).trans ?_
      apply mul_le_mul_of_nonneg_left _ hP
      rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _), Prod.norm_def]
      exact le_max_left _ _
    have hv : ‖fderiv ℝ U z (0,v.2)‖ ≤ ε * ‖v‖ := by
      apply (spatial ε he z v.2).trans
      apply mul_le_mul_of_nonneg_left _ he'
      rw [Prod.norm_def]
      exact le_max_right _ _
    rw [add_mul]
    refine le_trans ?_ (add_le_add hp hv)
    have hsum : (v.1,(0 : E n)) + (0,v.2) = v := by simp
    exact (show ‖fderiv ℝ U z v‖ = ‖fderiv ℝ U z (v.1,0) +
      fderiv ℝ U z (0,v.2)‖ by rw [← map_add, hsum]).le.trans (norm_add_le _ _)

end HTFirst.A
