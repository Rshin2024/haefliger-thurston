import FactorErrorContinuity

/-!
# Sharp fragmented expansion on actual diffeomorphisms

This is the estimate for the homogeneous top derivative plus the
explicit lower-order remainder, with no top-transport equations as
hypotheses. The only remaining analytic estimate needed for the
manuscript's form of this bound is on the norm of the lower remainder.
-/

noncomputable section
namespace HaefligerThurston.Factor
open Coordinates Partitions Set Metric MeasureTheory
open scoped ContDiff

section Inclusion
variable {X V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
  [NormedAddCommGroup V] (μ : Measure X) [μ.IsAddHaarMeasure]

omit [NormedSpace ℝ X] [FiniteDimensional ℝ X] [μ.IsAddHaarMeasure] in
lemma l2_scalar {u : X → ℝ} (hu : Continuous u) :
    lpNorm u 2 μ = size μ u := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num)
    hu.aestronglyMeasurable, size, Real.sqrt_eq_rpow]
  norm_num

lemma l2_majorant {u v : X → ℝ} {f : X → V}
    (hu : Continuous u) (hku : HasCompactSupport u)
    (hv : Continuous v) (hkv : HasCompactSupport v) (hf : Continuous f)
    (hh : ∀ x, ‖f x‖ ≤ u x + v x) :
    Real.sqrt (∫ x, ‖f x‖^2 ∂μ) ≤ size μ u + size μ v := by
  have h1 : MemLp u 2 μ := hu.memLp_of_hasCompactSupport hku
  have h2 : MemLp v 2 μ := hv.memLp_of_hasCompactSupport hkv
  have he := (lpNorm_mono_real (h1.add h2) hh).trans (lpNorm_add_le h1 (by norm_num))
  rw [l2_scalar μ hu,l2_scalar μ hv,lpNorm_eq_integral_norm_rpow_toReal
    (by norm_num) (by norm_num) hf.aestronglyMeasurable] at he
  rw [Real.sqrt_eq_rpow]
  simpa using he

end Inclusion

namespace Geometry.Data
variable {I : Type*} [Fintype I] [DecidableEq I]
  (μ : Measure (Space I)) [μ.IsAddHaarMeasure]
  {a : Atlas (Space I)} {δ η ε : ℝ} {g : Space I → Space I}
  (b : Data a δ η ε g) {r : ℕ}

lemma major_size {K L k C : ℝ} (hL : 0 ≤ L)
    (hρ : ∀ i x y, a.ρ i x ≤ a.ρ i y + L*‖x-y‖) (hc : a.Coefficients K L k C)
    (he : ε ≤ K*δ^2) (hr : 1 < r) :
    size μ (b.major C r) ≤
      expansion (Module.finrank ℝ (Space I)) r C δ * orderNorm μ r g := by
  obtain ⟨hc₀,hk,hkL,hkε,hcm,_,hcj⟩ := hc
  have hd := b.δpos
  have hε := b.εpos
  let n := Module.finrank ℝ (Space I)
  have hh : rate ((2*a.m+1)*n)*ε ≤ C*δ^2 := by
    calc
      _ ≤ rate ((2*a.m+1)*n)*(K*δ^2) :=
        mul_le_mul_of_nonneg_left he (rate_nn _)
      _ = rate ((2*a.m+1)*n)*K*δ^2 := (mul_assoc ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hcj (sq_nonneg _)
  have hdiff (i : Fin a.m) (x : Space I) :=
    (((b.T_smooth i).2.differentiable (by simp)) x).hasFDerivAt
  have hj (i : Fin a.m) (x : Space I) :
      |(fderiv ℝ (b.T i).symm x).det| ≤ (1+δ)^n*(1+C*δ^2) :=
    (b.jacobian_bound μ i x).trans
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl hh) (by positivity))
  have hmove (i : Fin a.m) (x : Space I) : a.ρ i (b.T i x) ≤ a.ρ i x + k*δ :=
    (b.weight_motion hL hρ i x).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hkL hd.le))
  have hsmall : 4*ε ≤ k*δ^2 := by
    linarith only [he, mul_le_mul_of_nonneg_right hkε (sq_nonneg δ)]
  obtain ⟨ha,hb⟩ := partition_bounds b.T a.ρ a.total hmove hk hd.le
    (by linarith [b.δsmall]) hsmall hcm
  have hi := zero_le_one.trans (inflation_one a.m)
  have hw : ∀ i x, 0 ≤ a.ρ i x + inflation a.m * (4*ε) :=
    fun i x => add_nonneg (a.nonneg i x) (by positivity)
  have hg : HasCompactSupport (fun x => ‖components I g r x‖) := by
    apply HasCompactSupport.intro (isCompact_closedBall (0:Space I) (1+δ/8))
    intro x hx
    have hs : ∀ y ∉ closedBall (0:Space I) (1+δ/8), g y = 0 := by
      intro y hy
      apply b.support
      simpa using hy
    exact norm_eq_zero.mpr (components_support isClosed_closedBall hs r x hx)
  exact sharp_transport μ b.T (fun i => fderiv ℝ (b.T i).symm) hdiff hj
    (by positivity) (by positivity) (by positivity)
    (L := (1+δ) * ((1+C*δ^2)/(1+δ))^r) (by positivity)
    (fun i x => a.ρ i x + inflation a.m * (4*ε))
    (fun i => (a.smooth i).continuous.add continuous_const) hw ha hb
    (components_smooth b.smooth r).continuous.norm hg
    (b.major_continuous C r) (b.major_compact C hr) (b.major_nonneg hc₀ r) (fun _ => le_rfl)

lemma exact_size {K L k C : ℝ} (hL : 0 ≤ L)
    (hρ : ∀ i x y, a.ρ i x ≤ a.ρ i y + L*‖x-y‖) (hc : a.Coefficients K L k C)
    (he : ε ≤ K*δ^2) (he' : ε ≤ 1/4) (hr : 1 < r) :
    orderNorm μ r (⇑(b.Φ a.m) - id) ≤
      expansion (Module.finrank ℝ (Space I)) r C δ * orderNorm μ r g +
        size μ (b.lower r) := by
  have hc' : rate (2*a.m+1)*ε ≤ C*δ^2 := by
    calc
      _ ≤ rate (2*a.m+1)*(K*δ^2) := mul_le_mul_of_nonneg_left he (rate_nn _)
      _ = rate (2*a.m+1)*K*δ^2 := (mul_assoc ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hc.2.2.2.2.2.1 (sq_nonneg _)
  have hz : components I id r = 0 := by
    funext x
    apply PiLp.ext
    intro u
    rw [components_apply contDiff_id]
    exact id_zero hr _ _
  rw [orderNorm,components_sub (b.product_smooth _).1 contDiff_id,hz,sub_zero]
  apply le_trans _ (add_le_add (b.major_size μ hL hρ hc he hr) le_rfl)
  exact l2_majorant μ (b.major_continuous C r) (b.major_compact C hr)
    (b.lower_continuous r) (b.lower_compact hr)
    (components_smooth (b.product_smooth _).1 _).continuous (b.pointwise hr he' hc')

/-- The radius growth and the constant C are fixed independently of r. -/
theorem dsharp (a : Atlas (Space I)) {K : ℝ} (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {δ η ε : ℝ} {g : Space I → Space I}
      (b : Data a δ η ε g), ε ≤ K*δ^2 → ε ≤ 1/4 → ∀ r, 1 < r →
        orderNorm μ r (⇑(b.Φ a.m) - id) ≤
          expansion (Module.finrank ℝ (Space I)) r C δ * orderNorm μ r g +
            size μ (b.lower r) := by
  obtain ⟨L,k,C,hL,hρ,hc⟩ := a.coefficients hK
  exact ⟨C,hc.1,fun b he he' _ hr => b.exact_size μ hL hρ hc he he' hr⟩

end Geometry.Data
end HaefligerThurston.Factor
