import FactorCoarse

/-!
# L² control of the auxiliary transport from the explicit lower terms
-/

noncomputable section
namespace HaefligerThurston.Factor.Geometry.Data
open MeasureTheory Set Metric Coordinates
open scoped ContDiff

variable {I : Type*} [Fintype I] [DecidableEq I] {a : Atlas (Space I)}
  {δ η ε : ℝ} {g : Space I → Space I} (b : Data a δ η ε g)
  (μ : Measure (Space I)) [μ.IsAddHaarMeasure]
  {r : ℕ} {M J : ℝ}

include b in
omit [DecidableEq I] in
lemma g_compact : HasCompactSupport g :=
  HasCompactSupport.intro (isCompact_closedBall (0:Space I) (1+δ/8)) (fun x hx =>
    b.support x (by simpa using hx))

lemma direct_integrable (r : ℕ) : Integrable (fun x => b.directSum r x ^ 2) μ := by
  have hc : Continuous (b.directSum r) := continuous_finsetSum _ fun i _ =>
    ((components_smooth b.smooth r).continuous.comp (b.T i).continuous).norm
  apply Continuous.integrable_of_hasCompactSupport (by fun_prop)
  apply HasCompactSupport.intro b.region_compact
  intro x hx
  have hs : ∀ y ∉ closedBall (0:Space I) (1+δ/8), g y = 0 :=
    fun y hy => b.support y (by simpa using hy)
  have hz (i : Fin a.m) : components I g r (b.T i x) = 0 :=
    components_support isClosed_closedBall hs r _ (fun h => hx (mem_iUnion.mpr ⟨i,h⟩))
  simp [directSum,hz]

lemma direct_bound (r : ℕ) (hj : ∀ i x, |(fderiv ℝ (b.T i).symm x).det| ≤ J) :
    (∫ x, b.directSum r x ^ 2 ∂μ) ≤
      (a.m:ℝ)^2 * J * (orderNorm μ r g)^2 := by
  let u := fun i x => ‖components I g r (b.T i x)‖
  have hk := component_compact b.g_compact r
  have hc := (components_smooth b.smooth r).continuous
  have hi (i : Fin a.m) : Integrable (fun x => u i x ^ 2) μ :=
    square_integrable (hc.comp (b.T i).continuous) (hk.comp_homeomorph _)
  have hb (i : Fin a.m) : (∫ x, u i x ^ 2 ∂μ) ≤ J * (orderNorm μ r g)^2 := by
    rw [order_sq]
    exact HaefligerThurston.Factor.pullback_bound μ (b.T i) (fderiv ℝ (b.T i).symm)
      (fun x => (((b.T_smooth i).2.differentiable (by simp)) x).hasFDerivAt)
      (hj i) (show Continuous (fun x => ‖components I g r x‖^2) by fun_prop)
      (hk.comp_left (g := fun y => ‖y‖^2) (by simp)) (fun x => sq_nonneg _)
  apply (lincomb_sq Finset.univ _ (fun _ => 1) u (b.directSum_nn r)
    (fun i _ => hi i) (fun x => by simp only [one_mul]; exact le_rfl)).trans
  apply (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => hb i)) (by positivity)).trans_eq
  simp only [one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,nsmul_eq_mul]
  ring

omit [μ.IsAddHaarMeasure] in
lemma lower_sq (r : ℕ) :
    (size μ (b.lower r))^2 = ∫ x, b.lower r x ^ 2 ∂μ :=
  Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)

def auxCost (m r : ℕ) (M J : ℝ) :=
  Real.sqrt ((10*3^m : ℝ)^2 * (2*(1 + (M^r)^2 * (m:ℝ)^2 * J)))

theorem auxiliary_bound (hr : 1 < r) (he : ε ≤ 1/4)
    (hm : 0 ≤ M) (hJ : 0 ≤ J) (hd : ∀ i x, ‖fderiv ℝ (b.T i) x‖ ≤ M)
    (hj : ∀ i x, |(fderiv ℝ (b.T i).symm x).det| ≤ J) (i : Fin a.m) :
    orderNorm μ r (b.T i) ≤ auxCost a.m r M J * (size μ (b.lower r) + orderNorm μ r g) := by
  have hi : Integrable (fun x => b.lower r x ^ 2) μ := by
    have hc := b.lower_continuous r
    exact Continuous.integrable_of_hasCompactSupport (by fun_prop)
      ((b.lower_compact hr).comp_left (g := fun y : ℝ => y^2) (by simp))
  have hh := binary_sq (μ := μ) (u := b.lower r) (v := b.directSum r)
    (w := fun x => ‖components I (b.T i) r x‖) (a := 10*3^a.m) (b := (10*3^a.m)*M^r)
    (fun _ => norm_nonneg _) hi (b.direct_integrable μ r)
    (fun x => by rw [mul_assoc (10*3^a.m) (M^r),← mul_add]; exact b.auxiliary_pointwise hr he hm hd i x)
  have h0 : 0 ≤ size μ (b.lower r) := Real.sqrt_nonneg _
  have h1 := order_nn μ r g
  have hl : size μ (b.lower r) ≤ size μ (b.lower r) + orderNorm μ r g := le_add_of_nonneg_right h1
  have hu : orderNorm μ r g ≤ size μ (b.lower r) + orderNorm μ r g := le_add_of_nonneg_left h0
  apply (sq_le_sq₀ (order_nn ..) (mul_nonneg (Real.sqrt_nonneg _) (add_nonneg h0 h1))).mp
  rw [order_sq,mul_pow,Real.sq_sqrt (by positivity)]
  apply hh.trans
  rw [← b.lower_sq μ r]
  apply le_trans (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 hl 2) (sq_nonneg _))
    (mul_le_mul_of_nonneg_left ((b.direct_bound μ r hj).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h1 hu 2) (by positivity))) (sq_nonneg _)))
      (by norm_num))
  exact le_of_eq (by ring)

end HaefligerThurston.Factor.Geometry.Data
