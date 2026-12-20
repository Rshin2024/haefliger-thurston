import FactorAverage
import FactorJetRay
import FactorSobolev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Homogeneous Sobolev estimate for compatible jets

Choose a positive-measure compact ball of directions sending every
point of the support outside the support. The weighted energy on each
ray and a change of variables prove the uniform embedding directly.
-/

noncomputable section
namespace HaefligerThurston.Factor.Jets
open MeasureTheory Set Metric

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [Nontrivial X] [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [μ.IsAddHaarMeasure]
  {V : ℕ → Type*} [∀ k, NormedAddCommGroup (V k)] [∀ k, InnerProductSpace ℝ (V k)]
  (D : ∀ k, V (k+1) →L[ℝ] X →L[ℝ] V k) {B : Set X}

theorem embedding (hB : IsCompact B) (hb : B ⊆ closedBall (0:X) 1)
    (m : ℕ) (hm : Module.finrank ℝ X ≤ 2*m) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (h : sections D B) x,
      ‖h.val k x‖ ≤ C * homogeneous μ hB (k+(m+1)) h := by
  obtain ⟨w,hw⟩ := exists_norm_eq X (by norm_num : (0:ℝ) ≤ 4)
  let K := closedBall w 1
  have hK : IsCompact K := isCompact_closedBall w 1
  have hp : 0 < μ.real K :=
    ENNReal.toReal_pos (measure_closedBall_pos μ w zero_lt_one).ne' hK.measure_lt_top.ne
  let A := rayCost D 5 k m
  have ha : 0 ≤ A := rayCost_nn ..
  refine ⟨Real.sqrt (A/μ.real K), Real.sqrt_nonneg _, ?_⟩
  intro h x
  have hn := apply_nonneg (homogeneous μ (D := D) hB (k+(m+1))) h
  by_cases hx : x ∈ B
  swap
  · rw [supported h _ _ hx, norm_zero]
    exact mul_nonneg (Real.sqrt_nonneg _) hn
  let j := k+(m+1)
  have hc : Continuous (fun z => ‖h.val j z‖^2) := by fun_prop
  have hsup : HasCompactSupport (fun z => ‖h.val j z‖^2) :=
    (compact_component hB h j).comp_left (g := fun y => ‖y‖^2) (by simp)
  have he : μ.real K * ‖h.val k x‖^2 ≤ A * ∫ z, ‖h.val j z‖^2 ∂μ := by
    apply Ray.average μ x hm hK hc hsup (fun _ => sq_nonneg _) ha
    intro v hv
    have hvw : ‖v-w‖ ≤ 1 := by
      rwa [← dist_eq_norm, ← mem_closedBall]
    have hv₁ : ‖v‖ ≤ 5 := by linarith [norm_sub_norm_le v w]
    have hv₂ : 3 ≤ ‖v‖ := by
      rw [norm_sub_rev] at hvw
      linarith [norm_sub_norm_le w v]
    have hout : x + v ∉ B := by
      intro hsum
      have hu := hb hsum
      have ht := hb hx
      rw [mem_closedBall, dist_zero_right] at hu ht
      have htri := norm_sub_le (x+v) x
      rw [add_sub_cancel_left] at htri
      linarith
    exact ray_bound h k m hv₁ hout
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hn)).mp
  rw [mul_pow, Real.sq_sqrt (by positivity), homogeneous_sq]
  rw [div_mul_eq_mul_div, le_div_iff₀ hp, mul_comm]
  exact he

/-- The compactness hypothesis in the smooth fixed point proof, now with
the actual homogeneous seminorms and without a Sobolev hypothesis. -/
theorem homogeneous_embedding (hB : IsCompact B) (hb : B ⊆ closedBall (0:X) 1)
    (s : ℕ) (hs : Module.finrank ℝ X + 2 ≤ 2*s) :
    ∀ k, ∃ (i : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ (h : sections D B) x,
      ‖h.val k x‖ ≤ C * homogeneous μ hB (s+i) h := by
  intro k
  obtain ⟨C,hc,he⟩ := embedding μ D hB hb (s-1) (by omega) k
  refine ⟨k,C,hc,?_⟩
  rw [show s+k = k+(s-1+1) by omega]
  exact he

end HaefligerThurston.Factor.Jets
