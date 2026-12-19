import FactorRealRemainder

/-!
# The variable translation estimate on homogeneous derivatives

The straight segment between id and a small change of variables
consists of smooth diffeomorphisms. Fubini and a uniform Jacobian
bound give one derivative of loss times the displacement size.
-/

noncomputable section
namespace HaefligerThurston.Factor
open MeasureTheory Set Metric Coordinates Geometry
open scoped ContDiff NNReal

namespace Coordinates
variable {I : Type*} [Fintype I] [DecidableEq I]
  {u f : Space I → Space I} {T : Space I ≃ₜ Space I}
  (μ : Measure (Space I)) [μ.IsAddHaarMeasure]

omit [DecidableEq I] in
lemma segment_map (hu : ContDiff ℝ ∞ u) (h₁ : ∀ x, ‖fderiv ℝ u x‖ ≤ 1/2)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    ∃ T : Space I ≃ₜ Space I, SmallMap T (t • u) := by
  have h (x) : ‖fderiv ℝ (t • u) x‖ ≤ 1/2 := by
    rw [fderiv_const_smul (hu.differentiable (by simp) x),norm_smul,Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans (h₁ x)
  have hc : ContDiff ℝ ∞ (t • u) := hu.const_smul t
  by_cases hs : Subsingleton (Space I)
  · exact ⟨Homeomorph.refl _,fun _ => Subsingleton.elim _ _,hc,contDiff_id,h⟩
  · let _ := not_subsingleton_iff_nontrivial.mp hs
    let L : ℝ≥0 := ⟨1/2,by norm_num⟩
    have hl : L < 1 := by rw [← NNReal.coe_lt_coe]; change (1:ℝ)/2 < 1; norm_num
    obtain ⟨T,ht,_,hi⟩ := perturbation hc hl (fun x => (NNReal.coe_le_coe).mp (h x))
    exact ⟨T,ht,hc,hi,h⟩

omit [DecidableEq I] in
lemma segment_integral {B : Set (Space I)} (hB : IsCompact B)
    (hu : ContDiff ℝ ∞ u) (h₁ : ∀ x, ‖fderiv ℝ u x‖ ≤ 1/2)
    {p g : Space I → ℝ} (hp : Continuous p) (hpb : ∀ x ∉ B, p x = 0)
    (hg : Continuous g) (hkg : HasCompactSupport g) (hng : ∀ x, 0 ≤ g x)
    {A : ℝ} (ha : 0 ≤ A)
    (hb : ∀ x ∈ B, p x ≤ A * ∫ t in (0:ℝ)..1, g (x+t • u x)) :
    (∫ x, p x ∂μ) ≤ A * ((2:ℝ)^Module.finrank ℝ (Space I) * ∫ x, g x ∂μ) := by
  let F := fun (x : Space I) (t : ℝ) => g (x + t • u x)
  let J := (2:ℝ)^Module.finrank ℝ (Space I)
  have hcu := hu.continuous
  have hfc : Continuous (Function.uncurry F) := by unfold F Function.uncurry; fun_prop
  have hint : Integrable (Function.uncurry F)
      ((μ.restrict B).prod (volume.restrict (Ioc (0:ℝ) 1))) := by
    rw [Measure.prod_restrict]
    exact (hfc.continuousOn.integrableOn_compact (hB.prod isCompact_Icc)).mono_set
      (Set.prod_mono_right Ioc_subset_Icc_self)
  have hl : IntegrableOn (fun x => ∫ t in Ioc (0:ℝ) 1, F x t) B μ := hint.integral_prod_left
  have hr : IntegrableOn (fun t => ∫ x in B, F x t ∂μ) (Ioc (0:ℝ) 1) volume :=
    hint.integral_prod_right
  have hleft : (∫ x in B, p x ∂μ) ≤ ∫ x in B, A * (∫ t in Ioc (0:ℝ) 1, F x t) ∂μ := by
    apply setIntegral_mono_on (hp.continuousOn.integrableOn_compact hB)
      (hl.const_mul A) hB.measurableSet
    intro x hx
    have h := hb x hx
    rw [intervalIntegral.integral_of_le zero_le_one] at h
    exact h
  have hright : (∫ t in Ioc (0:ℝ) 1, ∫ x in B, F x t ∂μ) ≤
      ∫ _ in Ioc (0:ℝ) 1, J * ∫ y, g y ∂μ := by
    apply setIntegral_mono_on hr (integrableOn_const (by simp [Real.volume_Ioc])) measurableSet_Ioc
    intro t ht
    obtain ⟨T,hT⟩ := segment_map hu h₁ (Ioc_subset_Icc_self ht)
    have hi := (hg.comp T.continuous).integrable_of_hasCompactSupport
      (μ := μ) (hkg.comp_homeomorph T)
    have hn : 0 ≤ᵐ[μ] (g ∘ T) := Filter.Eventually.of_forall fun x => hng (T x)
    have hj (x : Space I) : |(fderiv ℝ T.symm x).det| ≤ J :=
      det_bound μ _ (hT.speeds x).2
    have hc := (setIntegral_le_integral (s:=B) hi hn).trans
      (Factor.pullback_bound μ T (fderiv ℝ T.symm)
        (fun x => (hT.inverse.differentiable (by simp) x).hasFDerivAt) hj hg hkg hng)
    simpa only [Function.comp_def,hT.value,Pi.smul_apply] using hc
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hpb,integral_const_mul,
    integral_integral_swap hint] at hleft
  rw [setIntegral_const,Real.volume_real_Ioc,sub_zero,max_eq_left zero_le_one,one_smul] at hright
  exact hleft.trans (mul_le_mul_of_nonneg_left hright ha)

def segmentCost (I : Type*) [Fintype I] := 2 * Real.sqrt ((2:ℝ)^Module.finrank ℝ (Space I))

omit [DecidableEq I] in
lemma segmentCost_nn : 0 ≤ segmentCost I := by unfold segmentCost; positivity

def jetJump (f u : Space I → Space I) (r : ℕ) (x : Space I) :=
  ‖components I f r (x + u x) - components I f r x‖

lemma jetJump_continuous (hf : ContDiff ℝ ∞ f) (hu : ContDiff ℝ ∞ u) (r : ℕ) :
    Continuous (jetJump f u r) := by
  have hc := (components_smooth hf r).continuous
  exact ((hc.comp (continuous_id.add hu.continuous)).sub hc).norm

lemma segment_jump {B : Set (Space I)} (hB : IsCompact B)
    (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f)
    (hu : ContDiff ℝ ∞ u) (h₁ : ∀ x, ‖fderiv ℝ u x‖ ≤ 1/2)
    {V : ℝ} (hV : 0 ≤ V) (hv : ∀ x ∈ B, ‖u x‖ ≤ V)
    (r : ℕ) (hz : ∀ x ∉ B, jetJump f u r x = 0) :
    size μ (jetJump f u r) ≤ segmentCost I * V * orderNorm μ (r+1) f := by
  have hs : ∀ x ∉ tsupport f, f x = 0 := by
    intro x hx
    by_contra hn
    exact hx (subset_tsupport f hn)
  let h := lift (isClosed_tsupport _) hf hs
  have hc : Continuous (fun x => ‖components I f (r+1) x‖^2) := by
    have := (components_smooth hf (r+1)).continuous
    fun_prop
  have hpc : Continuous (fun x => jetJump f u r x ^ 2) := by
    have := jetJump_continuous hf hu r
    fun_prop
  have hi := segment_integral μ hB hu h₁ hpc
    (fun x hx => by simp [hz x hx]) hc
    ((component_compact hk (r+1)).comp_left (g:=fun z => ‖z‖^2) (by simp))
    (fun _ => sq_nonneg _) (by positivity : 0 ≤ 4*(‖curry I r‖*V)^2)
  have hb (x : Space I) (hx : x ∈ B) :
      jetJump f u r x ^ 2 ≤ 4*(‖curry I r‖*V)^2 *
        ∫ t in (0:ℝ)..1, ‖components I f (r+1) (x+t • u x)‖^2 := by
    let q := fun t => Jets.ray h r x (u x) t - h.val r (x+u x)
    have hd : ∀ t, HasDerivAt q (Jets.slope h r x (u x) t) t :=
      fun t => (Jets.ray_deriv h r x (u x) t).sub_const _
    have hq : q 1 = 0 := by simp [q,Jets.ray]
    have h₀ := Ray.initial hd (Jets.slope_cont ..) hq
    have h₂ := Jets.energy_slope h 0 r x (hv x hx)
    have he := h₀.trans (mul_le_mul_of_nonneg_left h₂ (by norm_num))
    rw [jetJump,norm_sub_rev]
    simp only [Ray.energy,q,Jets.ray,zero_smul,add_zero,mul_zero,pow_zero,one_mul,
      ← mul_assoc] at he
    exact he
  have he := hi hb
  rw [← order_sq] at he
  apply Real.sqrt_le_iff.mpr
  have hn := order_nn μ (r+1) f
  refine ⟨mul_nonneg (mul_nonneg segmentCost_nn hV) hn,he.trans ?_⟩
  unfold segmentCost
  conv => rhs; rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
  have hv' := mul_le_of_le_one_left hV (curry_le I r)
  apply (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hv' 2) (by norm_num : (0:ℝ) ≤ 4))
    (by positivity)).trans
  exact le_of_eq (by ring)

end Coordinates
end HaefligerThurston.Factor
