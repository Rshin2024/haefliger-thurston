import Peak.PDefs
import Peak.CEntry
import FiniteCritical.CalculusJacobian
import Mathlib.Algebra.Order.Group.MinMax

/-! Control of mask features on the actor net. -/
namespace Peak.P
open Metric Filter

private theorem pair_close {d : Shape} {n k : ℕ} (hk : k < n)
    {x y x' y' : E d} (hx : dist x x' ≤ (wh n ^ 12)⁻¹)
    (hy : dist y y' ≤ (wh n ^ 12)⁻¹) :
    dist (min 8 (band n k / ((n:ℝ)+1) * dist x y))
      (min 8 (band n k / ((n:ℝ)+1) * dist x' y')) ≤ 2 / wh n := by
  have hw : 0 < wh n := by unfold wh; positivity
  have hb : 0 ≤ band n k := by unfold band wh; positivity
  have hscale : band n k / ((n:ℝ)+1) ≤ wh n ^ 11 := by
    refine (div_le_self hb (le_add_of_nonneg_left (Nat.cast_nonneg n))).trans ?_
    rw [band, pow_succ (wh n) 10]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hk.le) (by positivity)
  have hd := (dist_dist_dist_le x y x' y').trans (add_le_add hx hy)
  rw [Real.dist_eq] at hd ⊢
  refine (abs_min_sub_min_le_max 8 _ 8 _).trans (max_le ?_ ?_)
  · rw [sub_self, abs_zero]
    positivity
  rw [← mul_sub, abs_mul, abs_of_nonneg (div_nonneg hb (by positivity))]
  refine (mul_le_mul hscale hd (abs_nonneg _) (by positivity)).trans ?_
  exact le_of_eq (by field_simp; ring)

theorem feature_close (d : Shape) : FeatureClose d := by
  intro J C R ε _hC he
  let := FiniteDimensional.proper ℝ (Matrix d)
  have hc := isCompact_closedBall (0 : Matrix d) (C + 1)
  have hd := (Critical.Calculus.det_smooth (E d)).continuous.continuousOn
    (s := closedBall (0 : Matrix d) (C + 1))
  obtain ⟨K, hK⟩ := hc.exists_bound_of_continuousOn hd
  obtain ⟨δ, hδ, hdet⟩ :=
    Metric.uniformContinuousOn_iff_le.mp (hc.uniformContinuousOn_of_continuous hd) ε he
  have hmem {f : D d} (hf : ctrl C f) (x : E d) :
      fderiv ℝ (f : E d → E d) x ∈ closedBall (0 : Matrix d) (C + 1) :=
    mem_closedBall_zero_iff.mpr (hf.fderiv_bound x)
  have hA : 1 ≤ max K 8 := (by norm_num : (1:ℝ) ≤ 8).trans (le_max_right ..)
  refine ⟨max K 8, hA, ?_⟩
  have hw : Tendsto wh atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)
  filter_upwards [hw.eventually (eventually_ge_atTop (1 / δ)),
      hw.eventually (eventually_ge_atTop (2 / ε))] with n hn hn'
  intro G hG F F' hF hF' ha k hk y hy
  have h1 : 1 ≤ wh n := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)
  have hp : 0 < wh n := zero_lt_one.trans_le h1
  have small : (wh n ^ 6)⁻¹ ≤ δ := by
    rw [← one_div, div_le_iff₀ (pow_pos hp _), mul_comm]
    exact (div_le_iff₀ hδ).mp (hn.trans (le_self_pow₀ h1 (by decide)))
  have small' : 2 / wh n ≤ ε := by
    rw [div_le_iff₀ hp, mul_comm]
    exact (div_le_iff₀ he).mp hn'
  have h0 := zero_le_one.trans hA
  simp only [features, Prod.norm_def, Prod.dist_eq, max_le_iff]
  constructor
  · refine ⟨(pi_norm_le_iff_of_nonneg h0).mpr ?_,
      (pi_norm_le_iff_of_nonneg h0).mpr ?_, ?_⟩
    · intro j
      exact (hK _ (hmem (hF j) y)).trans (le_max_left ..)
    · intro p
      rw [Real.norm_eq_abs, abs_of_nonneg]
      · exact (min_le_left ..).trans (le_max_right ..)
      · unfold band wh
        positivity
    · rw [Real.norm_eq_abs]
      exact (hG y).trans hA
  · refine ⟨(dist_pi_le_iff he.le).mpr ?_, (dist_pi_le_iff he.le).mpr ?_, ?_⟩
    · intro j
      apply hdet _ (hmem (hF j) y) _ (hmem (hF' j) y)
      rw [dist_eq_norm]
      exact (ha j y hy).2.trans small
    · intro p
      exact (pair_close hk (ha p.1 y hy).1 (ha p.2 y hy).1).trans small'
    · rw [dist_self]
      exact he.le

end Peak.P
