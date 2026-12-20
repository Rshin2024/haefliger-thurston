import FiniteDirect.Order
import FiniteDirect.FastLift
import FiniteDirect.FastContract

/-! Uniform control of a smooth lifted parameter in a rapidly expanding
local coordinate. The zero coefficients also vanish under differentiation. -/
noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteOrderTools.FiniteGerms.Front.SmoothLift
open scoped ContDiff Topology
open Hur.SphereGlue Filter Set

variable {n m i : ℕ} {d : FramedCover n m (Edge i)} {b : Buffer d} {δ : ℝ}
    (S : SmoothLift b δ)

lemma continuous_value : Continuous (fun x => S.W x (S.r x)) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply (((S.smooth x).continuous.comp S.r.continuous).continuousAt).congr_of_eventuallyEq
  exact (S.agree x).mono fun _ h => h.eq_of_nhds.symm

lemma continuous_derivative : Continuous (fun x => fderiv ℝ (S.W x) (S.r x)) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have h := ((S.smooth x).continuous_fderiv (by simp)).comp S.r.continuous
  apply h.continuousAt.congr_of_eventuallyEq
  exact (S.agree x).mono fun _ he => he.fderiv_eq.symm

lemma derivative_permitted (x : Edge i) (v : Model n) :
    b.Permitted x (fderiv ℝ (S.W x) (S.r x) v) := by
  intro a ha
  let L : Param n m →L[ℝ] Op n :=
    (ContinuousLinearMap.proj a : Coef n m →L[ℝ] Op n).comp (ContinuousLinearMap.fst ℝ _ _)
  have e : L ∘ S.W x =ᶠ[𝓝 (S.r x)] 0 := (S.permit x).mono fun _ h => h a ha
  have ht := e.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_zero, fderiv_comp _ L.differentiableAt
    ((S.smooth x).differentiable (by simp) _), L.fderiv] at ht
  exact DFunLike.congr_fun ht v

omit [FiniteDirect.Regularity] in
private lemma inverse_bound {K : ℝ} (hK : 0 < K) (M : FiniteGerms.GL (Model n))
    (h : ∀ v, K * ‖v‖ ≤ ‖(M⁻¹).val v‖) : ‖M.val‖ ≤ K⁻¹ := by
  apply M.val.opNorm_le_bound (inv_nonneg.mpr hK.le)
  intro v
  apply (le_inv_mul_iff₀ hK).mpr
  have e : (M⁻¹).val (M.val v) = v := DFunLike.congr_fun M.inv_val v
  exact (h _).trans_eq (congrArg norm e)

/-- Both the displacement and the contribution of the parameter derivative
in the moving inverse frame can be made arbitrarily small. -/
theorem adjust (hi : i < n) {ε : ℝ} (hε : 0 < ε) :
    ∃ (Φ : Model n → Model n) (M : C(Edge i,FiniteGerms.GL (Model n))),
      ContDiff ℝ FiniteDirect.order Φ ∧ (∀ x, ‖Φ (S.r x)‖ < ε) ∧
      (∀ x, ((M x)⁻¹).val = fderiv ℝ Φ (S.r x)) ∧
      (∀ x, ‖(fderiv ℝ (S.W x) (S.r x)).comp (M x).val‖ < ε) ∧
      ∃ p, (S.r.prodMk M).Homotopic (ContinuousMap.const _ p) := by
  let _ : CompactSpace (Edge i) := (sphereHomeo i).symm.compactSpace
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn
    (f := fun x => fderiv ℝ (S.W x) (S.r x)) S.continuous_derivative.continuousOn
  let K := (|C|+1)/ε
  have hK : 0 < K := by unfold K; positivity
  obtain ⟨Φ,hΦ,h⟩ := Fast.exists_map hi hε hK
  have hu (x : Model n) (hx : x ∈ Fast.plane n i) : IsUnit (fderiv ℝ Φ x) :=
    Fast.derivative_unit_of_bound hK (h x hx).2
  obtain ⟨M,hm,hp⟩ := Fast.inverse_frame S.inside hΦ hu
  refine ⟨Φ,M,hΦ,fun x => (h _ (S.inside x)).1,hm,fun x => ?_,hp⟩
  have hM : ‖(M x).val‖ ≤ K⁻¹ := by
    apply inverse_bound hK
    rw [hm]
    exact (h _ (S.inside x)).2
  refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_comp_le _ _)
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_left hM (norm_nonneg _)) ?_)
  apply (mul_inv_lt_iff₀ hK).mpr
  rw [show ε*K = |C|+1 from mul_div_cancel₀ _ hε.ne']
  exact (hC x (mem_univ x)).trans_lt (lt_add_of_le_of_pos (le_abs_self C) zero_lt_one)

end FiniteOrderTools.FiniteGerms.Front.SmoothLift
