import FactorRealBuild

/-!
# The inner top derivative in a nonlinear composition

The first derivative of the outer displacement multiplies the top
derivative of the inner displacement with constant exactly one.
Everything else is paid for by the outer high norm and lower norms.
-/

noncomputable section
namespace HaefligerThurston.Factor
open MeasureTheory Set Metric Coordinates Partitions Geometry
open scoped ContDiff

namespace Coordinates
variable {I : Type*} [Fintype I] [DecidableEq I]
  {g u : Space I → Space I} {T : Space I ≃ₜ Space I} {r : ℕ}
  {B K : Set (Space I)} {M J A H L : ℝ}

lemma components_add (hg : ContDiff ℝ ∞ g) (hu : ContDiff ℝ ∞ u) (k : ℕ) :
    components I (u + g) k = components I u k + components I g k := by
  funext x
  apply PiLp.ext
  intro t
  rw [components_apply (show ContDiff ℝ ∞ (u+g) from hu.add hg),add_top hu hg,
    Pi.add_apply,PiLp.add_apply,components_apply hu,components_apply hg]

lemma composition_identity (hg : ContDiff ℝ ∞ g) (ht : ContDiff ℝ ∞ (⇑T))
    (hu : ContDiff ℝ ∞ u) (ha : ∀ x, iteratedFDeriv ℝ r T x = iteratedFDeriv ℝ r u x)
    (x : Space I) :
    components I (g ∘ T) r x =
      evalArray (iteratedFDeriv ℝ r g (T x)) (fderiv ℝ T x) +
      onBlocks (Fin r → I) (fderiv ℝ g (T x)) (components I u r x) + errorArray g T r x := by
  apply PiLp.ext
  intro t
  rw [components_apply (hg.comp ht),PiLp.add_apply,PiLp.add_apply,onBlocks_apply,
    components_apply hu,← ha x]
  change _ = iteratedFDeriv ℝ r g (T x) (fun j => fderiv ℝ T x (axes t j)) +
    fderiv ℝ g (T x) (iteratedFDeriv ℝ r T x (axes t)) + err g T (axes t) x
  rw [err,add_sub_cancel]

lemma composition_point (hg : ContDiff ℝ ∞ g) (ht : ContDiff ℝ ∞ (⇑T))
    (hu : ContDiff ℝ ∞ u) (ha : ∀ x, iteratedFDeriv ℝ r T x = iteratedFDeriv ℝ r u x)
    (hL : ∀ z, ‖fderiv ℝ g z‖ ≤ L) (hM : ∀ z, ‖fderiv ℝ T z‖ ≤ M) (x : Space I) :
    ‖components I (g ∘ T) r x‖ ≤
      L * ‖components I u r x‖ + (M^r * ‖components I g r (T x)‖ + ‖errorArray g T r x‖) := by
  rw [composition_identity hg ht hu ha x, ← add_assoc,add_comm (L*_)]
  apply (norm_add_le ..).trans
  apply add_le_add _ le_rfl
  apply (norm_add_le ..).trans
  exact add_le_add
    ((Coordinates.pullback_bound hg (T x) _).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hM x) r) (norm_nonneg _)))
    (ContinuousLinearMap.le_of_opNorm_le _ ((onBlocks_le ..).trans (hL (T x))) _)

variable (μ : Measure (Space I)) [μ.IsAddHaarMeasure]

omit [Fintype I] [DecidableEq I] [μ.IsAddHaarMeasure] in
lemma scale_size (u : Space I → ℝ) (hL : 0 ≤ L) :
    size μ (fun x => L * u x) = L * size μ u := by
  unfold size
  simp_rw [mul_pow]
  rw [integral_const_mul,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hL]

omit [DecidableEq I] in
lemma sum_size {f k : Space I → ℝ} (hf : Continuous f) (hk : Continuous k)
    (hf' : HasCompactSupport f) :
    size μ (f+k) ≤ size μ f + size μ k := by
  rw [← l2_scalar μ (show Continuous (f+k) from hf.add hk),← l2_scalar μ hf,← l2_scalar μ hk]
  exact lpNorm_add_le (hf.memLp_of_hasCompactSupport hf') (by norm_num)

lemma order_add (hg : ContDiff ℝ ∞ g) (hu : ContDiff ℝ ∞ u)
    (hkg : HasCompactSupport g) (hku : HasCompactSupport u) (r : ℕ) :
    orderNorm μ r (u+g) ≤ orderNorm μ r u + orderNorm μ r g := by
  rw [orderNorm,components_add hg hu]
  exact l2_majorant μ (components_smooth hu r).continuous.norm (component_compact hku r).norm
    (components_smooth hg r).continuous.norm (component_compact hkg r).norm
    ((components_smooth hu r).continuous.add (components_smooth hg r).continuous)
    (fun x => norm_add_le _ _)

lemma pull_size (hg : ContDiff ℝ ∞ g) (hk : HasCompactSupport g)
    (hi : ContDiff ℝ ∞ (⇑T.symm)) (hj : ∀ x, |(fderiv ℝ T.symm x).det| ≤ J)
    (hJ : 0 ≤ J) (r : ℕ) :
    size μ (fun x => ‖components I g r (T x)‖) ≤ Real.sqrt J * orderNorm μ r g := by
  have hC := (components_smooth hg r).continuous
  have hv : Continuous (fun y => ‖components I g r y‖^2) := by fun_prop
  have hh := Factor.pullback_bound μ T (fderiv ℝ T.symm)
    (fun x => (hi.differentiable (by simp) x).hasFDerivAt) hj hv
    ((component_compact hk r).comp_left (g := fun z => ‖z‖^2) (by simp)) (fun _ => sq_nonneg _)
  rw [size,orderNorm,← Real.sqrt_mul hJ]
  exact Real.sqrt_le_sqrt hh

variable {μ}

omit [μ.IsAddHaarMeasure] in
lemma error_continuous (hc : Controls μ B K r M J A H g u T) :
    Continuous (errorArray g T r) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin r → I => Space I)).comp
    (continuous_pi (fun t => chain_continuous hc.trans hc.outer (axes t)))

omit [μ.IsAddHaarMeasure] in
lemma error_compact (hB : IsCompact B) (hK : IsCompact K) (hr : 1 < r)
    (hc : Controls μ B K r M J A H g u T) : HasCompactSupport (errorArray g T r) := by
  apply HasCompactSupport.intro hK
  intro x hx
  apply PiLp.ext
  intro t
  change err g T (axes t) x = 0
  rw [err_sum hr hc.outer hc.trans]
  exact Finset.sum_eq_zero fun c _ => term_support hB.isClosed hc (by omega) c _ x hx

variable (μ)

/-- Only the low uniform bound on the outer derivative enters the
coefficient of the inner top-order norm. -/
theorem composition_order (hB : IsCompact B) (hK : IsCompact K)
    (hr : 3 < r) (hm : 1 ≤ M) (hj : 1 ≤ J) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {g u : Space I → Space I} {T : Space I ≃ₜ Space I} {A H L : ℝ},
      Controls μ B K r M J A H g u T → (∀ z, ‖fderiv ℝ g z‖ ≤ L) →
      orderNorm μ r (g ∘ T) ≤
        L * orderNorm μ r u + (M^r * Real.sqrt J * orderNorm μ r g + C*H) := by
  obtain ⟨D,hD,herr⟩ := array_remainder μ hB hK hr hm hj
  refine ⟨Real.sqrt D,Real.sqrt_nonneg _,?_⟩
  intro g u T A H L h hL
  have hM := zero_le_one.trans hm
  have hl := (norm_nonneg _).trans (hL 0)
  have hh := (h.low.trans_le h.high).le
  have hkg := HasCompactSupport.intro hB h.zero_g
  have hku := HasCompactSupport.intro hB h.zero_u
  let a := fun x => L * ‖components I u r x‖
  let b := fun x => M^r * ‖components I g r (T x)‖
  let e := fun x => ‖errorArray g T r x‖
  have ha : Continuous a := continuous_const.mul (components_smooth h.inner r).continuous.norm
  have hb : Continuous b := continuous_const.mul
    ((components_smooth h.outer r).continuous.comp T.continuous).norm
  have he : Continuous e := (error_continuous h).norm
  have ha' : HasCompactSupport a :=
    HasCompactSupport.mul_left (f := fun _ => L) (component_compact hku r).norm
  have hb' : HasCompactSupport b := HasCompactSupport.mul_left (f := fun _ => M^r)
    ((component_compact hkg r).comp_homeomorph T).norm
  have he' : HasCompactSupport e := (error_compact hB hK (by omega) h).norm
  have hz : size μ e ≤ Real.sqrt D * H := by
    rw [size,Real.sqrt_le_iff,mul_pow,Real.sq_sqrt hD]
    exact ⟨by positivity,herr h⟩
  have hq := pull_size μ h.outer hkg h.inverse h.jacobian (zero_le_one.trans hj) r
  have hz' : size μ b ≤ M^r * Real.sqrt J * orderNorm μ r g := by
    unfold b
    rw [scale_size μ _ (pow_nonneg hM _),mul_assoc]
    exact mul_le_mul_of_nonneg_left hq (pow_nonneg hM _)
  apply (l2_majorant μ ha ha' (hb.add he) (hb'.add he')
    (components_smooth (h.outer.comp h.trans) r).continuous
    (composition_point h.outer h.trans h.inner (h.affine r (by omega)) hL h.first)).trans
  apply add_le_add _ ((sum_size μ hb he hb').trans (add_le_add hz' hz))
  exact (scale_size μ (fun x => ‖components I u r x‖) hl).le

end Coordinates
end HaefligerThurston.Factor
