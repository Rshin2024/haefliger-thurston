import FactorRealSegment

/-!
# Pointwise separation of the composition difference

In the outer top derivative the change of input slots is small by
multilinearity. The remaining change of argument is a variable
translation. The inner top derivative carries the small first derivative
of the outer displacement.
-/

noncomputable section
namespace HaefligerThurston.Factor.Coordinates
open MeasureTheory Set Metric Partitions Geometry Geometry.Data
open scoped ContDiff

variable {I : Type*} [Fintype I] [DecidableEq I]
  {u f : Space I → Space I} {T : Space I ≃ₜ Space I}
  {A : ℝ} {r : ℕ}

def tensorCost (I : Type*) [Fintype I] (r : ℕ) : ℝ :=
  Real.sqrt (Fintype.card (Fin r → I)) * r * (2:ℝ)^(r-1)

omit [DecidableEq I] in
lemma tensorCost_nn (r : ℕ) : 0 ≤ tensorCost I r := by unfold tensorCost; positivity

lemma tensor_change (hf : ContDiff ℝ ∞ f) (h : SmallMap T u) (ha : 0 ≤ A)
    (hu : ∀ x, ‖fderiv ℝ u x‖ ≤ A) (r : ℕ) (x : Space I) :
    ‖evalArray (iteratedFDeriv ℝ r f (T x)) (fderiv ℝ T x) - components I f r (T x)‖ ≤
      tensorCost I r * A * ‖components I f r (T x)‖ := by
  let B := ‖components I f r (T x)‖
  have hn : 0 ≤ B := norm_nonneg _
  have he : fderiv ℝ T x = ContinuousLinearMap.id ℝ (Space I) + fderiv ℝ u x := by
    rw [show ⇑T = id + u from funext h.value]
    exact ((hasFDerivAt_id x).add ((h.smooth.differentiable (by simp) x).hasFDerivAt)).fderiv
  apply le_trans (b := Real.sqrt (Fintype.card (Fin r → I)) * (B*r*2^(r-1)*A))
  · apply array_le (by positivity)
    intro t
    let v := axes t
    let w := fun j => fderiv ℝ T x (v j)
    have hv : ‖v‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr
      (fun i => (axes_norm t i).le)
    have hw : ‖w‖ ≤ 2 := by
      apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 2)).mpr
      intro i
      exact ((fderiv ℝ T x).le_of_opNorm_le_of_le (h.speeds x).1
        (axes_norm t i).le).trans_eq (mul_one _)
    have hd : ‖w-v‖ ≤ A := by
      apply (pi_norm_le_iff_of_nonneg ha).mpr
      intro i
      change ‖fderiv ℝ T x (v i) - v i‖ ≤ A
      rw [he,add_apply,ContinuousLinearMap.id_apply,add_sub_cancel_left]
      exact ((fderiv ℝ u x).le_of_opNorm_le_of_le (hu x) (axes_norm t i).le).trans_eq (mul_one _)
    rw [PiLp.sub_apply,components_apply hf]
    apply ((iteratedFDeriv ℝ r f (T x)).norm_image_sub_le w v).trans
    rw [Fintype.card_fin]
    have hmax : max ‖w‖ ‖v‖ ≤ 2 := max_le hw (hv.trans (by norm_num))
    have hop : ‖iteratedFDeriv ℝ r f (T x)‖ ≤ B := array_to_op hf r _
    gcongr
  · unfold tensorCost B
    exact le_of_eq (by ring)

lemma difference_point (hf : ContDiff ℝ ∞ f) (h : SmallMap T u)
    (hk : WithinTwo u) (ha : 0 ≤ A) (hu : ∀ x, ‖fderiv ℝ u x‖ ≤ A)
    (hl : ∀ x, ‖fderiv ℝ f x‖ ≤ A) (hr : 2 ≤ r) (x : Space I) :
    ‖components I (f ∘ T - f) r x‖ ≤
      tensorCost I r * A * ‖components I f r (T x)‖ + jetJump f u r x +
      A * ‖components I u r x‖ + ‖errorArray f T r x‖ := by
  let V := evalArray (iteratedFDeriv ℝ r f (T x)) (fderiv ℝ T x)
  let W := onBlocks (Fin r → I) (fderiv ℝ f (T x)) (components I u r x)
  let P := components I f r (T x)
  let Z := components I f r x
  have e : components I (f ∘ T - f) r x = (V-P)+(P-Z)+W+errorArray f T r x := by
    rw [components_sub (hf.comp h.forward) hf,Pi.sub_apply,
      composition_identity hf h.forward h.smooth ((h.change hk).affine r hr)]
    change V + W + errorArray f T r x - Z = _
    abel
  have hz : ‖P-Z‖ = jetJump f u r x := by unfold P Z jetJump; rw [h.value]
  have hw : ‖W‖ ≤ A * ‖components I u r x‖ :=
    ContinuousLinearMap.le_of_opNorm_le _ ((onBlocks_le ..).trans (hl (T x))) _
  rw [e]
  apply (norm_add_le ..).trans
  apply add_le_add _ le_rfl
  apply (norm_add_le ..).trans
  apply add_le_add _ hw
  exact (norm_add_le ..).trans (add_le_add (tensor_change hf h ha hu r x) hz.le)

variable (μ : Measure (Space I)) [μ.IsAddHaarMeasure]

/-- Compact support and continuity travel with each scalar L² bound. -/
structure L2Bound (g : Space I → ℝ) (C : ℝ) : Prop where
  continuous : Continuous g
  compact : HasCompactSupport g
  le : size μ g ≤ C

namespace L2Bound
variable {μ} {g k : Space I → ℝ} {C D : ℝ}

omit [DecidableEq I] in
lemma add (a : L2Bound μ g C) (b : L2Bound μ k D) : L2Bound μ (g+k) (C+D) :=
  ⟨a.continuous.add b.continuous,a.compact.add b.compact,
    (sum_size μ a.continuous b.continuous a.compact).trans (add_le_add a.le b.le)⟩

omit [Fintype I] [DecidableEq I] [μ.IsAddHaarMeasure] in
lemma scale (a : L2Bound μ g C) {t : ℝ} (ht : 0 ≤ t) :
    L2Bound μ (fun x => t*g x) (t*C) :=
  ⟨continuous_const.mul a.continuous,HasCompactSupport.mul_left (f:=fun _ => t) a.compact,
    (scale_size μ g ht).le.trans (mul_le_mul_of_nonneg_left a.le ht)⟩

lemma certify (a : L2Bound μ g C) (h : ∀ x, ‖components I f r x‖ ≤ g x) :
    orderNorm μ r f ≤ C := by
  apply le_trans _ a.le
  apply Real.sqrt_le_sqrt
  have hi : Integrable (fun x => g x ^ 2) μ :=
    Continuous.integrable_of_hasCompactSupport (by have := a.continuous; fun_prop)
      (a.compact.comp_left (g:=fun y : ℝ => y^2) (by norm_num))
  apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _) hi
  exact Filter.Eventually.of_forall (fun x => pow_le_pow_left₀ (norm_nonneg _) (h x) 2)

end L2Bound

end HaefligerThurston.Factor.Coordinates
