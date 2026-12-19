import PrefixPhaseIntegral
import EvaluationNorm
/-!
# Equivariant lifts of smooth torus maps

An actual oriented diffeomorphism induces a new half-open fundamental
domain. This proves the exact coefficient change of variables, before
any Fourier approximation is made.
-/
noncomputable section
namespace HaefligerThurston.Prefix.Phase
open MeasureTheory Set Metric Filter Smooth Evaluation
open scoped Topology ContDiff RealInnerProductSpace
variable {ι : Type} [Fintype ι] [DecidableEq ι] {b : Frame ι}

structure Lift (b : Frame ι) where
  h : Space ι ≃ₜ Space ι
  smooth : ContDiff ℝ ∞ h
  backward : ContDiff ℝ ∞ h.symm
  deck : ∀ v : Lattice b, ∀ x, h (v.val + x) = v.val + h x
  oriented : ∀ x, 0 ≤ (fderiv ℝ h x).det

namespace Lift
variable (Y : Lift b)

def asMap : Evaluation.Map ι := ⟨Y.h,Y.smooth⟩

def J (i j : ι) : Fun ι := d j (Y.asMap.coord i)

lemma J_apply (i j : ι) (x : Space ι) :
    value x (Y.J i j) = (fderiv ℝ Y.h x (unit j)) i :=
  Y.asMap.value_d_coord _ _ _

omit [DecidableEq ι] in
lemma derivative_periodic : Periodic b (fderiv ℝ Y.h) := by
  intro v x
  have ha : HasFDerivAt (fun y => v.val + y) (ContinuousLinearMap.id ℝ (Space ι)) x :=
    (hasFDerivAt_id x).const_add _
  have he := (Y.smooth.differentiable (by simp) (v.val+x)).hasFDerivAt.comp
    (f:=fun y => v.val + y) x ha
  rw [ContinuousLinearMap.comp_id,show Y.h ∘ (fun y => v.val + y) = fun y => v.val + Y.h y
    from funext (Y.deck v)] at he
  exact he.unique ((Y.smooth.differentiable (by simp) x).hasFDerivAt.const_add _)

lemma J_per (i j : ι) : Per b (Y.J i j) := by
  intro v x
  change value _ (Y.J i j) = value _ (Y.J i j)
  rw [J_apply,J_apply,Y.derivative_periodic v x]

omit [DecidableEq ι] in
lemma inverse_deck (v : Lattice b) (x : Space ι) :
    Y.h.symm (v.val + x) = v.val + Y.h.symm x := by
  apply Y.h.injective;rw [Homeomorph.apply_symm_apply,Y.deck,Homeomorph.apply_symm_apply]

omit [DecidableEq ι] in
lemma image (μ : Measure (Space ι)) :
    IsAddFundamentalDomain (Lattice b) (Y.h '' (tile b)) μ := by
  apply IsAddFundamentalDomain.mk'
    (Y.h.measurableEmbedding.measurableSet_image.mpr (ZSpan.fundamentalDomain_measurableSet b)).nullMeasurableSet
  intro x
  obtain ⟨v,hv,hu⟩ := ZSpan.exist_unique_vadd_mem_fundamentalDomain b (Y.h.symm x)
  refine ⟨v,⟨_,hv,?_⟩,?_⟩
  · change Y.h ((v:Space ι) + Y.h.symm x) = (v:Space ι) + x
    rw [Y.deck,Homeomorph.apply_symm_apply]
  · rintro w ⟨y,hy,he⟩
    apply hu
    change Y.h y = w.val + x at he
    have h : w.val + Y.h.symm x = y := by
      rw [← Y.inverse_deck,← he,Homeomorph.symm_apply_apply]
    change w.val + Y.h.symm x ∈ ZSpan.fundamentalDomain b
    rwa [h]

omit [DecidableEq ι] in
lemma change (μ : Measure (Space ι)) [μ.IsAddHaarMeasure] {f : Space ι → ℂ}
    (hf : Periodic b f) :
    (∫ x in tile b, f x ∂μ) =
      ∫ x in tile b, (fderiv ℝ Y.h x).det • f (Y.h x) ∂μ := by
  have : Countable (Lattice b) := countable_of_Lindelof_of_discrete
  rw [(ZSpan.isAddFundamentalDomain' b μ).setIntegral_eq (Y.image μ) hf]
  rw [integral_image_eq_integral_abs_det_fderiv_smul μ
    (ZSpan.fundamentalDomain_measurableSet b)
    (fun x _ => (Y.smooth.differentiable (by simp) x).hasFDerivAt.hasFDerivWithinAt)
    Y.h.injective.injOn]
  simp only [abs_of_nonneg (Y.oriented _)]

def jacobian : Fun ι := ∑ σ : Equiv.Perm ι,
  K ι (((Equiv.Perm.sign σ : ℤ):ℝ)) * ∏ i, Y.J (σ i) i

lemma jacobian_apply (x : Space ι) :
    value x Y.jacobian = (fderiv ℝ Y.h x).det := by
  let u := (EuclideanSpace.basisFun ι ℝ).toBasis
  change _ = (fderiv ℝ Y.h x).toLinearMap.det
  rw [←LinearMap.det_toMatrix u,Matrix.det_apply',jacobian,map_sum]
  apply Finset.sum_congr rfl;intro σ _
  rw [map_mul,value_K,map_prod]
  congr 1
  apply Finset.prod_congr rfl;intro i _
  rw [J_apply,LinearMap.toMatrix_apply]
  simp [u,unit]

lemma jacobian_per : Per b Y.jacobian := by
  intro v x
  change value _ Y.jacobian = value _ Y.jacobian
  rw [jacobian_apply,jacobian_apply,Y.derivative_periodic v x]

end Lift
end HaefligerThurston.Prefix.Phase
