import Family.JacIntegral

/-! Bounds for the integral of the derivative near the zero set. -/
noncomputable section
namespace HTFamily.Jac
open MeasureTheory Filter Set Metric Critical
open scoped ContDiff Topology
variable {d : ℕ}

private theorem decompose (x : E d) : ∑ i, x i • basis i = x := by
  simpa only [EuclideanSpace.basisFun_repr,EuclideanSpace.basisFun_apply,basis]
    using (EuclideanSpace.basisFun (I d) ℝ).sum_repr x

private theorem vector_le (x : E d) : ‖x‖ ≤ ∑ i, |x i| := by
  calc
    ‖x‖ = ‖∑ i, x i • basis i‖ := congrArg norm (decompose x).symm
    _ ≤ _ := (norm_sum_le _ _).trans (by
      simp [norm_smul,basis])

theorem matrix_le (A : Matrix d) : ‖A‖ ≤ ∑ j, ∑ i, |(A (basis j)) i| := by
  refine A.opNorm_le_bound (by positivity) fun x => ?_
  have he : A x = ∑ j, x j • A (basis j) := by
    conv => lhs; arg 2; rw [← decompose x]
    rw [map_sum]
    exact Finset.sum_congr rfl (fun j _ => map_smul _ _ _)
  rw [he,Finset.sum_mul]
  apply (norm_sum_le _ _).trans
  refine Finset.sum_le_sum fun j _ => ?_
  rw [norm_smul,mul_comm]
  exact mul_le_mul (vector_le _) (x.norm_apply_le j) (norm_nonneg _) (by positivity)

def coord (i : I d) : E d →L[ℝ] ℝ := EuclideanSpace.proj i

variable {f : E d → E d} {C M : ℝ}

theorem deriv_comp (h : ContDiff ℝ 2 f) (i : I d) (x v : E d) :
    fderiv ℝ (coord i ∘ f) x v = (fderiv ℝ f x v) i := by
  rw [((coord i).hasFDerivAt.comp x
        (h.differentiable (by norm_num) x).hasFDerivAt).fderiv]
  rfl

theorem second (h : ContDiff ℝ 2 f) (i j : I d) (x : E d) :
    ‖fderiv ℝ (fun z => fderiv ℝ (coord i ∘ f) z (basis j)) x (basis j)‖ ≤
      ‖iteratedFDeriv ℝ 2 f x‖ := by
  let v := basis j
  have hv : ‖v‖ = 1 := by simp [v,basis]
  let g : E d → E d := fun z => fderiv ℝ f z v
  have e : (fun z => fderiv ℝ (coord i ∘ f) z (basis j)) = coord i ∘ g :=
    funext fun y => deriv_comp h i y v
  have hdf := (h.fderiv_right (m:=1) (by norm_num)).differentiable one_ne_zero
  have hg : DifferentiableAt ℝ g x := (hdf x).clm_apply (differentiableAt_const _)
  rw [e,((coord i).hasFDerivAt.comp x hg.hasFDerivAt).fderiv,ContinuousLinearMap.comp_apply]
  refine le_trans (PiLp.norm_apply_le _ i) ?_
  unfold g
  rw [fderiv_clm_apply (u:=fun _ => v) (hdf x) (differentiableAt_const _)]
  have e0 : fderiv ℝ (fun _ : E d => v) x = 0 := (hasFDerivAt_const v x).fderiv
  rw [e0, ContinuousLinearMap.comp_zero, zero_add]
  change ‖fderiv ℝ (fderiv ℝ f) x v v‖ ≤ _
  have he := (fderiv ℝ (fderiv ℝ f) x).le_opNorm v
  have hu := (fderiv ℝ (fderiv ℝ f) x v).le_opNorm v
  rw [hv,mul_one] at he hu
  rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv] at he
  exact hu.trans he


theorem integral_matrix (hf : ContDiff ℝ 2 f)
    (hs : tsupport f ⊆ closedBall 0 C)
    (hM : ∀ x, ‖iteratedFDeriv ℝ 2 f x‖ ≤ M)
    (u : ℝ) (hu : 0 < u)
    (A : Set (E d)) (hA : MeasurableSet A) (hd : ∀ x ∈ A, ‖f x‖ ≤ u^2) :
    (∫ x in A, ‖fderiv ℝ f x‖) ≤
       (2 * (d:ℝ)) * ((2 * d) *
        (u * (1 + 4*M) * volume.real (closedBall (0 : E d) C))) := by
  have hc : HasCompactSupport f :=
    (isCompact_closedBall (0:E d) C).of_isClosed_subset (isClosed_tsupport _) hs
  have hdf := hf.continuous_fderiv (by norm_num)
  let Z := fun (j i : I d) (x : E d) => |(fderiv ℝ f x (basis j)) i|
  have hZ (j i : I d) : Integrable (Z j i) volume := by
    have h1 : Continuous (Z j i) :=
      ((coord i).continuous.comp (hdf.clm_apply continuous_const)).abs
    refine h1.integrable_of_hasCompactSupport (HasCompactSupport.intro
       (isCompact_closedBall (0:E d) C) (fun x hx => ?_))
    simp [Z,fderiv_of_notMem_tsupport ℝ (show x ∉ tsupport f from fun v => hx (hs v))]
  have hsum j : Integrable (fun x => ∑ i, Z j i x) volume :=
    integrable_finsetSum _ (fun i _ => hZ j i)
  have hr := hdf.norm.integrable_of_hasCompactSupport (hc.fderiv ℝ).norm (μ:=volume)
  have ib : ∀ j i, (∫ x in A, Z j i x) ≤
      u * (1 + 4*M) * volume.real (closedBall (0 : E d) C) := by
    intro j i
    have co : tsupport (coord i ∘ f) ⊆ closedBall 0 C := by
      apply Subset.trans _ hs
      refine closure_mono ?_
      intro x hx hz
      rw [Function.mem_support] at hx
      exact hx (by rw [Function.comp_apply,hz,map_zero])
    have small (x) (e : x ∈ A) : |(coord i ∘ f) x| ≤ u^2 := by
      rw [← Real.norm_eq_abs]
      exact ((f x).norm_apply_le i).trans (hd x e)
    have hw := entry_integral ((coord i).contDiff.comp hf) (basis j)
      C M u hu co (fun x => (second hf i j x).trans (hM x)) A hA small
    simpa only [deriv_comp hf,Z] using hw
  have t := (integrable_finsetSum Finset.univ (fun j _ => hsum j))
  apply le_trans (setIntegral_mono_on hr.integrableOn t.integrableOn hA
    (fun x _ => matrix_le (fderiv ℝ f x)))
  rw [integral_finsetSum Finset.univ (fun i _ => (hsum i).integrableOn (s:=A))]
  calc
    _ ≤ ∑ _ : I d, ∑ _ : I d, u * (1+4*M) * volume.real (closedBall (0 : E d) C) := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [integral_finsetSum Finset.univ (fun i _ => (hZ j i).integrableOn (s:=A))]
      exact Finset.sum_le_sum fun i _ => ib j i
    _ = _ := by simp [I, nsmul_eq_mul]

end HTFamily.Jac
