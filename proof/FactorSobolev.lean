import FactorJets
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.Positivity

/-!
# Continuous homogeneous L² seminorms on supported jets

All integrals are taken over the entire source. The proof of continuity
uses a single compact-open neighborhood on the common support.
-/

noncomputable section
namespace HaefligerThurston.Factor.Jets
open MeasureTheory Set Metric
open scoped ENNReal Topology

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [μ.IsAddHaarMeasure]
  {V : ℕ → Type*} [∀ k, NormedAddCommGroup (V k)] [∀ k, NormedSpace ℝ (V k)]
  {D : ∀ k, V (k+1) →L[ℝ] X →L[ℝ] V k} {B : Set X}

omit [MeasurableSpace X] [BorelSpace X] in
lemma compact_component (hB : IsCompact B) (h : sections D B) (j : ℕ) :
    HasCompactSupport (h.val j : X → V j) :=
  HasCompactSupport.intro hB (supported h j)

def homogeneous (hB : IsCompact B) (j : ℕ) : Seminorm ℝ (sections D B) where
  toFun h := lpNorm (h.val j) 2 μ
  map_zero' := lpNorm_zero 2 μ
  add_le' h g := lpNorm_add_le (g := ⇑(g.val j))
    ((h.val j).continuous.memLp_of_hasCompactSupport (compact_component hB h j)) (by norm_num)
  neg' h := lpNorm_neg (h.val j) 2 μ
  smul' a h := lpNorm_const_smul a (h.val j) μ

lemma homogeneous_eq (hB : IsCompact B) (j : ℕ) (h : sections D B) :
    homogeneous μ hB j h = Real.sqrt (∫ x, ‖h.val j x‖^2 ∂μ) := by
  change lpNorm (h.val j) 2 μ = _
  have hm : MemLp (h.val j) 2 μ :=
    (h.val j).continuous.memLp_of_hasCompactSupport (compact_component hB h j)
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hm.1, Real.sqrt_eq_rpow]
  norm_num

lemma homogeneous_sq (hB : IsCompact B) (j : ℕ) (h : sections D B) :
    (homogeneous μ hB j h)^2 = ∫ x, ‖h.val j x‖^2 ∂μ := by
  rw [homogeneous_eq, Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _))]

lemma continuous_homogeneous (hB : IsCompact B) (j : ℕ) :
    Continuous (homogeneous μ (D := D) hB j) := by
  apply Seminorm.continuous' (r := Real.sqrt (μ.real B))
  let U := {f : C(X,V j) | MapsTo f B (ball (0 : V j) 1)}
  have ho : IsOpen U := ContinuousMap.isOpen_setOfPred_mapsTo hB isOpen_ball
  have he : Continuous (fun h : sections D B => h.val j) :=
    (continuous_apply j).comp continuous_subtype_val
  have hz : (0 : C(X,V j)) ∈ U := fun _ _ => mem_ball_self zero_lt_one
  apply Filter.mem_of_superset ((ho.preimage he).mem_nhds
    (show (0 : sections D B) ∈ (fun h : sections D B => h.val j) ⁻¹' U from hz))
  intro h hh
  rw [Seminorm.mem_closedBall_zero, homogeneous_eq]
  apply Real.sqrt_le_sqrt
  have hc : Continuous (fun x => ‖h.val j x‖^2) := by fun_prop
  have hf : ∀ x ∉ B, ‖h.val j x‖^2 = 0 := by
    intro x hx
    rw [supported h j x hx, norm_zero]; norm_num
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (μ := μ) hf]
  have hu : (∫ x in B, ‖h.val j x‖^2 ∂μ) ≤ ∫ _ in B, (1:ℝ) ∂μ := by
    apply setIntegral_mono_on (hc.continuousOn.integrableOn_compact hB)
      (integrableOn_const hB.measure_lt_top.ne) hB.measurableSet
    intro x hx
    have hball := (show MapsTo (h.val j) B (ball (0 : V j) 1) from hh) hx
    rw [mem_ball, dist_zero_right] at hball
    exact pow_le_one₀ (norm_nonneg _) hball.le
  simpa only [setIntegral_const, smul_eq_mul, mul_one] using hu

end HaefligerThurston.Factor.Jets
