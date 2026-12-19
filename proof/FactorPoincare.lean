import FactorEmbedding

/-!
# Compact-support Poincaré inequality for the derivative seminorms

A fixed translation sends every support point outside the support.
Integrating the ray estimate and using translation invariance gives the
one-order inequality. Induction bounds the full sum of lower norms by
the exact top-order seminorm.
-/

noncomputable section
namespace HaefligerThurston.Factor.Jets
open MeasureTheory Set Metric

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [μ.IsAddHaarMeasure]

lemma integrate_shift {B : Set X} (hB : IsCompact B) (v : X)
    {f g : X → ℝ} (hf : Continuous f) (hfb : ∀ x ∉ B, f x = 0)
    (hg : Continuous g) (hkg : HasCompactSupport g) (hng : ∀ x, 0 ≤ g x)
    {A : ℝ} (ha : 0 ≤ A) (hb : ∀ x ∈ B, f x ≤ A * ∫ t in (0:ℝ)..1, g (x+t • v)) :
    (∫ x, f x ∂μ) ≤ A * ∫ x, g x ∂μ := by
  let F := fun (x : X) (t : ℝ) => g (x + t • v)
  have hfc : Continuous (Function.uncurry F) := by
    unfold F Function.uncurry
    fun_prop
  have hint : Integrable (Function.uncurry F)
      ((μ.restrict B).prod (volume.restrict (Ioc (0:ℝ) 1))) := by
    rw [Measure.prod_restrict]
    exact (hfc.continuousOn.integrableOn_compact (hB.prod isCompact_Icc)).mono_set
      (Set.prod_mono_right Ioc_subset_Icc_self)
  have hl : IntegrableOn (fun x => ∫ t in Ioc (0:ℝ) 1, F x t) B μ :=
    hint.integral_prod_left
  have hr : IntegrableOn (fun t => ∫ x in B, F x t ∂μ) (Ioc (0:ℝ) 1) volume :=
    hint.integral_prod_right
  have h1 : (∫ x in B, f x ∂μ) ≤ ∫ x in B, A * (∫ t in Ioc (0:ℝ) 1, F x t) ∂μ := by
    apply setIntegral_mono_on (hf.continuousOn.integrableOn_compact hB)
      (hl.const_mul A) hB.measurableSet
    intro x hx
    have h := hb x hx
    rw [intervalIntegral.integral_of_le zero_le_one] at h
    exact h
  have h2 : (∫ t in Ioc (0:ℝ) 1, ∫ x in B, F x t ∂μ) ≤
      ∫ _ in Ioc (0:ℝ) 1, ∫ y, g y ∂μ := by
    apply setIntegral_mono_on hr (integrableOn_const (by simp [Real.volume_Ioc])) measurableSet_Ioc
    intro t _
    let T := Homeomorph.addRight (t • v)
    have hi := (hg.comp T.continuous).integrable_of_hasCompactSupport
      (μ := μ) (hkg.comp_homeomorph T)
    have hnn : 0 ≤ᵐ[μ] (g ∘ T) := Filter.Eventually.of_forall fun x => hng (T x)
    exact (setIntegral_le_integral (s := B) hi hnn).trans_eq
      (integral_add_right_eq_self g (t • v))
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hfb, integral_const_mul,
    integral_integral_swap hint] at h1
  rw [setIntegral_const, Real.volume_real_Ioc, sub_zero, max_eq_left zero_le_one, one_smul] at h2
  exact h1.trans (mul_le_mul_of_nonneg_left h2 ha)

variable [Nontrivial X] {V : ℕ → Type*} [∀ k, NormedAddCommGroup (V k)]
  [∀ k, InnerProductSpace ℝ (V k)]
  (D : ∀ k, V (k+1) →L[ℝ] X →L[ℝ] V k) {B : Set X}

lemma poincare (hB : IsCompact B) (hb : B ⊆ closedBall (0:X) 1) (k : ℕ)
    (h : sections D B) :
    homogeneous μ hB k h ≤ (8*‖D k‖) * homogeneous μ hB (k+1) h := by
  obtain ⟨v,hv⟩ := exists_norm_eq X (by norm_num : (0:ℝ) ≤ 4)
  apply (sq_le_sq₀ (apply_nonneg _ _) (mul_nonneg (by positivity) (apply_nonneg _ _))).mp
  rw [mul_pow, homogeneous_sq, homogeneous_sq]
  apply integrate_shift μ hB v (by fun_prop) _ (by fun_prop) _
    (fun _ => sq_nonneg _) (sq_nonneg _)
  · intro x hx
    have hout : x + v ∉ B := by
      intro hsum
      have hu := hb hsum
      have ht := hb hx
      rw [mem_closedBall, dist_zero_right] at hu ht
      have htri := norm_sub_le (x+v) x
      rw [add_sub_cancel_left] at htri
      linarith
    have he := ray_bound h k 0 (show ‖v‖ ≤ 4 from hv.le) hout
    simp only [rayCost, Ray.energy, ray, mul_zero, pow_zero, one_mul] at he
    rwa [show (8*‖D k‖)^2 = 4*(‖D k‖*4)^2 by ring]
  · intro x hx
    simp [supported h _ _ hx]
  · exact (compact_component hB h (k+1)).comp_left (g := fun y => ‖y‖^2) (by simp)

theorem lower_norms (hB : IsCompact B) (hb : B ⊆ closedBall (0:X) 1) (r : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ h : sections D B,
      (∑ k ∈ Finset.range (r+1), homogeneous μ hB k h) ≤ C * homogeneous μ hB r h := by
  induction r with
  | zero => exact ⟨1,le_rfl, fun h => by simp⟩
  | succ r ih =>
    obtain ⟨C,hc,hl⟩ := ih
    have hc₀ := zero_le_one.trans hc
    refine ⟨1 + C*(8*‖D r‖), le_add_of_nonneg_right (by positivity), ?_⟩
    intro h
    rw [Finset.sum_range_succ]
    linarith only [hl h, mul_le_mul_of_nonneg_left (poincare μ D hB hb r h) hc₀]

end HaefligerThurston.Factor.Jets
