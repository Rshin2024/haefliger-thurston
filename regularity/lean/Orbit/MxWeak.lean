import Orbit.WBase
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Topology.ContinuousMap.Compact

/-! A common ultralimit measure for all continuous tests on the compact mark space. -/
noncomputable section
namespace HTOrbit.Mx
open Filter MeasureTheory Metric
open scoped Topology CompactlySupported

section
variable {d : Shape} {Y : Type} [TopologicalSpace Y] [CompactSpace Y]

private def empirical (N : ℕ → ℕ) (R : ℝ) (marks : ℕ → ℕ → E d → Y)
    (W : C_c(Y,ℝ)) (m : ℕ) : ℝ :=
  avg fun k : Fin (N m) => ∫ x in closedBall (0 : E d) R, W (marks m k.val x)

private theorem empirical_bound (N : ℕ → ℕ) (hN : ∀ m, 0 < N m) (R : ℝ)
    (marks : ℕ → ℕ → E d → Y) (W : C_c(Y,ℝ)) (m : ℕ) :
    ‖empirical N R marks W m‖ ≤ ‖W.toContinuousMap‖ * volume.real (closedBall (0 : E d) R) := by
  have h : 0 < (N m : ℝ) := Nat.cast_pos.mpr (hN m)
  unfold empirical avg
  rw [Fintype.card_fin, norm_div, Real.norm_of_nonneg h.le]
  apply (div_le_iff₀ h).mpr
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _k : Fin (N m), ‖W.toContinuousMap‖ * volume.real (closedBall (0 : E d) R) := by
      apply Finset.sum_le_sum
      intro k _
      exact norm_setIntegral_le_of_norm_le_const (isCompact_closedBall _ _).measure_lt_top
        (fun x _ => W.toContinuousMap.norm_coe_le_norm (marks m k.val x))
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]

private theorem empirical_limit (N : ℕ → ℕ) (hN : ∀ m, 0 < N m) (R : ℝ)
    (marks : ℕ → ℕ → E d → Y) (W : C_c(Y,ℝ)) :
    Tendsto (empirical N R marks W) (hyperfilter ℕ).toFilter
      (𝓝 (limUnder (hyperfilter ℕ).toFilter (empirical N R marks W))) := by
  have h : closedBall (0 : ℝ) (‖W.toContinuousMap‖ * volume.real (closedBall (0 : E d) R))
      ∈ (hyperfilter ℕ).map (empirical N R marks W) := by
    rw [Ultrafilter.mem_map]
    exact Eventually.of_forall fun m =>
      mem_closedBall_zero_iff.mpr (empirical_bound N hN R marks W m)
  obtain ⟨y, _, hy⟩ := (isCompact_closedBall _ _).ultrafilter_le_nhds' _ h
  exact tendsto_nhds_limUnder ⟨y, hy⟩

omit [CompactSpace Y] in
private theorem empirical_integrable (R : ℝ) (marks : ℕ → ℕ → E d → Y)
    (hc : ∀ m k, Continuous (marks m k)) (W : C_c(Y,ℝ)) (m k : ℕ) :
    IntegrableOn (fun x => W (marks m k x)) (closedBall (0 : E d) R) :=
  (W.continuous.comp (hc m k)).continuousOn.integrableOn_compact (isCompact_closedBall _ _)

private def limitingFunctional (N : ℕ → ℕ) (hN : ∀ m, 0 < N m) (R : ℝ)
    (marks : ℕ → ℕ → E d → Y) (hc : ∀ m k, Continuous (marks m k)) :
    C_c(Y,ℝ) →ₚ[ℝ] ℝ where
  toFun W := limUnder (hyperfilter ℕ).toFilter (empirical N R marks W)
  map_add' W V := by
    apply Tendsto.limUnder_eq
    refine ((empirical_limit N hN R marks W).add (empirical_limit N hN R marks V)).congr ?_
    intro m
    unfold empirical avg
    rw [← add_div, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    exact (integral_add (empirical_integrable R marks hc W m k.val)
      (empirical_integrable R marks hc V m k.val)).symm
  map_smul' c W := by
    apply Tendsto.limUnder_eq
    refine ((empirical_limit N hN R marks W).const_mul c).congr ?_
    intro m
    unfold empirical avg
    rw [← mul_div_assoc, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun k _ =>
      (integral_const_mul c (fun x => W (marks m k.val x))).symm
  monotone' W V h := by
    apply le_of_tendsto_of_tendsto (empirical_limit N hN R marks W)
      (empirical_limit N hN R marks V)
    refine Eventually.of_forall fun m => div_le_div_of_nonneg_right
      (Finset.sum_le_sum fun k _ => ?_) (Nat.cast_nonneg _)
    exact integral_mono (empirical_integrable R marks hc W m k.val)
      (empirical_integrable R marks hc V m k.val) (fun x => h (marks m k.val x))

end

/-- The average of the pushforwards over the bands has a finite weak ultralimit. -/
theorem weak_limit {d : Shape} {Y : Type} [TopologicalSpace Y] [CompactSpace Y]
    [T2Space Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    (N : ℕ → ℕ) (hN : ∀ m, 0 < N m) (R : ℝ) (marks : ℕ → ℕ → E d → Y)
    (hc : ∀ m k, Continuous (marks m k)) :
    ∃ μ : Measure Y, IsFiniteMeasure μ ∧ ∀ W : C(Y,ℝ),
      Tendsto (fun m => avg fun k : Fin (N m) =>
        ∫ x in closedBall (0 : E d) R, W (marks m k.val x))
        (hyperfilter ℕ).toFilter (𝓝 (∫ y, W y ∂μ)) := by
  let Λ := limitingFunctional N hN R marks hc
  refine ⟨RealRMK.rieszMeasure Λ, inferInstance, fun W => ?_⟩
  let W' : C_c(Y,ℝ) := ⟨W, HasCompactSupport.of_compactSpace W⟩
  change Tendsto (empirical N R marks W') _ (𝓝 (∫ y, W' y ∂RealRMK.rieszMeasure Λ))
  rw [RealRMK.integral_rieszMeasure]
  exact empirical_limit N hN R marks W'

end HTOrbit.Mx
