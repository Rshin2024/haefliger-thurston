import Orbit.PDefs
import Orbit.CEntry
import FiniteCritical.CalculusJacobian
import Mathlib.Algebra.Order.Group.MinMax

/-! Uniform control of the translated feature coordinates on the actor net. -/
namespace HTOrbit.P
open Metric Filter

private theorem pair_close {d : Shape} {n k : ℕ} (hk : k < n)
    {x y x' y' : E d} (hx : dist x x' ≤ (wh n ^ 12)⁻¹)
    (hy : dist y y' ≤ (wh n ^ 12)⁻¹) :
    dist (near n k x y) (near n k x' y') ≤ 2 / wh n := by
  have hw : 0 < wh n := by unfold wh; positivity
  have hb : 0 ≤ band n k := by unfold band wh; positivity
  have hscale : band n k ≤ wh n ^ 11 := by
    rw [band, pow_succ (wh n) 10]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hk.le) (by positivity)
  have hd := (dist_dist_dist_le x y x' y').trans (add_le_add hx hy)
  rw [Real.dist_eq] at hd ⊢
  unfold near
  refine (abs_max_sub_max_le_max 0 _ 0 _).trans (max_le ?_ ?_)
  · rw [sub_self, abs_zero]
    positivity
  rw [sub_sub_sub_cancel_left, abs_sub_comm, ← sub_div, ← mul_sub, abs_div,
    abs_mul, abs_of_nonneg hb, abs_of_pos (by positivity : (0:ℝ) < n + 1)]
  refine (div_le_self (by positivity) (le_add_of_nonneg_left (Nat.cast_nonneg n))).trans ?_
  refine (mul_le_mul hscale hd (abs_nonneg _) (by positivity)).trans ?_
  exact le_of_eq (by field_simp; ring)

private theorem shifted_close {d : Shape} {n : ℕ} {C R : ℝ} (hC : 1 ≤ C)
    {g g' h h' : D d} (hg : ctrl C g) (hh' : ctrl C h')
    (hgg' : actorClose g g' (R+C) n) {x : E d} (hx : x ∈ closedBall (0:E d) R)
    (hv : dist (h x) (h' x) ≤ (wh n ^ 12)⁻¹) :
    dist (fderiv ℝ (g : E d → E d) (h x)) (fderiv ℝ (g' : E d → E d) (h' x)) ≤
      (C+1) / wh n ^ 6 := by
  have hm : h' x ∈ closedBall (0:E d) (R+C) := by
    refine mem_closedBall_zero_iff.mpr ?_
    calc
      ‖h' x‖ = ‖x + (h' x - x)‖ := by rw [add_sub_cancel]
      _ ≤ ‖x‖ + ‖h' x - x‖ := norm_add_le _ _
      _ ≤ R + C := add_le_add (mem_closedBall_zero_iff.mp hx) (hh'.1.size x).value
  have h1 : 1 ≤ wh n := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)
  have hp : 0 < wh n := zero_lt_one.trans_le h1
  have he : (wh n ^ 12)⁻¹ ≤ (wh n ^ 6)⁻¹ :=
    (inv_le_inv₀ (pow_pos hp _) (pow_pos hp _)).mpr (pow_le_pow_right₀ h1 (by decide))
  refine (dist_triangle _ (fderiv ℝ (g : E d → E d) (h' x)) _).trans ?_
  rw [dist_eq_norm, dist_eq_norm, div_eq_mul_inv, add_mul, one_mul]
  exact add_le_add ((hg.fderiv_lip _ _).trans
    (mul_le_mul_of_nonneg_left (hv.trans he) (zero_le_one.trans hC))) (hgg' _ hm).2

theorem feature_close (d : Shape) : FeatureClose d := by
  intro J C R L ε hC hL he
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
  have hA : 1 ≤ max K (C+1) :=
    hC.trans ((le_add_of_nonneg_right zero_le_one).trans (le_max_right ..))
  refine ⟨max K (C+1), hA, ?_⟩
  have hw : Tendsto wh atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)
  have hmin := lt_min he hδ
  filter_upwards [hw.eventually (eventually_ge_atTop ((C+1) / min ε δ)),
    hw.eventually (eventually_ge_atTop (L / ε)),
    hw.eventually (eventually_ge_atTop (2 / ε))] with n hn hm hp
  intro G hG hLip F F' hF hF' ha k hk y hy
  have h1 : 1 ≤ wh n := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)
  have hw0 : 0 < wh n := zero_lt_one.trans_le h1
  have small : (C+1) / wh n ^ 6 ≤ min ε δ := by
    rw [div_le_iff₀ (pow_pos hw0 _), mul_comm]
    exact (div_le_iff₀ hmin).mp (hn.trans (le_self_pow₀ h1 (by decide)))
  have small' : 2 / wh n ≤ ε := by
    rw [div_le_iff₀ hw0, mul_comm]
    exact (div_le_iff₀ he).mp hp
  have hpos := zero_le_one.trans hC
  have hy' : y ∈ closedBall (0:E d) (R+C) :=
    closedBall_subset_closedBall (le_add_of_nonneg_right hpos) hy
  have hshift (i j : Fin J) :
      dist (fderiv ℝ (F i : E d → E d) (F j y))
        (fderiv ℝ (F' i : E d → E d) (F' j y)) ≤ min ε δ :=
    (shifted_close hC (hF i) (hF' j) (ha i) hy (ha j y hy').1).trans small
  have h0 := zero_le_one.trans hA
  simp only [features, Prod.norm_def, Prod.dist_eq, max_le_iff]
  constructor
  · refine ⟨(pi_norm_le_iff_of_nonneg h0).mpr ?_, (pi_norm_le_iff_of_nonneg h0).mpr ?_,
      (pi_norm_le_iff_of_nonneg h0).mpr ?_, (pi_norm_le_iff_of_nonneg h0).mpr ?_⟩
    · intro i
      rw [Real.norm_eq_abs]
      exact (hG _).trans hA
    · intro p
      exact ((hF p.1).fderiv_bound _).trans (le_max_right ..)
    · intro p
      exact (hK _ (hmem (hF p.1) _)).trans (le_max_left ..)
    · intro p
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left ..)]
      refine (max_le zero_le_one (sub_le_self _ ?_)).trans hA
      unfold band wh
      positivity
  · refine ⟨(dist_pi_le_iff he.le).mpr ?_, (dist_pi_le_iff he.le).mpr ?_,
      (dist_pi_le_iff he.le).mpr ?_, (dist_pi_le_iff he.le).mpr ?_⟩
    · intro i
      have hl := zero_lt_one.trans_le hL
      rw [Real.dist_eq]
      refine (hLip _ _).trans ((mul_le_mul_of_nonneg_left (ha i y hy').1 (by positivity)).trans ?_)
      rw [show L * wh n ^ 8 * (wh n ^ 12)⁻¹ = L / wh n ^ 4 by field_simp,
        div_le_iff₀ (pow_pos hw0 _), mul_comm]
      exact (div_le_iff₀ he).mp (hm.trans (le_self_pow₀ h1 (by decide)))
    · intro p
      exact (hshift p.1 p.2).trans (min_le_left ..)
    · intro p
      exact hdet _ (hmem (hF p.1) _) _ (hmem (hF' p.1) _)
        ((hshift p.1 p.2).trans (min_le_right ..))
    · intro p
      exact (pair_close hk (ha p.1 y hy').1 (ha p.2 y hy').1).trans small'

end HTOrbit.P
