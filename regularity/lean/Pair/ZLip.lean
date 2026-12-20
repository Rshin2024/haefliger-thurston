import Pair.ZDefs
import Pair.PFormLaws
import Pair.CDetBounds
import Mathlib.Algebra.Order.Group.MinMax

/-! # Spatial Lipschitz estimates for masks with the frequency held fixed -/
noncomputable section
namespace HTPair
open Metric

private theorem z_jac_lip (d : Shape) {C : ℝ} (hc : 0 ≤ C) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ {f : D d}, ctrl C f → ∀ y z, dist (jac f y) (jac f z) ≤
      R * dist y z := by
  let := FiniteDimensional.proper ℝ (Matrix d)
  have hd := Critical.Calculus.det_smooth (E d)
  obtain ⟨R, hr⟩ := (isCompact_closedBall (0 : Matrix d) (C+1)).exists_bound_of_continuousOn
    (hd.continuous_fderiv (by simp)).continuousOn
  refine ⟨max 0 R * C, mul_nonneg (le_max_left ..) hc, ?_⟩
  intro f hf y z
  have hm (w : E d) : fderiv ℝ (f : E d → E d) w ∈
      closedBall (0 : Matrix d) (C+1) := mem_closedBall_zero_iff.mpr (hf.fderiv_bound w)
  rw [dist_eq_norm]
  refine ((convex_closedBall (0 : Matrix d) (C+1)).norm_image_sub_le_of_norm_fderiv_le
    (fun w _ => hd.differentiable (by simp) w) hr (hm z) (hm y)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul (le_max_right 0 R) (hf.fderiv_lip y z) (norm_nonneg _) (le_max_left ..)

private theorem z_near_lip {d : Shape} (n k : ℕ) (x y x' y' : E d) :
    dist (near n k x y) (near n k x' y') ≤
      band n k / ((n:ℝ)+1) * (dist x x' + dist y y') := by
  have hb : 0 ≤ band n k := by unfold band wh; positivity
  have hd := dist_dist_dist_le x y x' y'
  rw [Real.dist_eq] at hd ⊢
  unfold near
  refine (abs_max_sub_max_le_max 0 _ 0 _).trans (max_le ?_ ?_)
  · rw [sub_self, abs_zero]
    positivity
  rw [sub_sub_sub_cancel_left, abs_sub_comm, ← sub_div, ← mul_sub, abs_div, abs_mul,
    abs_of_nonneg hb, abs_of_pos (by positivity : (0:ℝ) < n + 1), ← div_mul_eq_mul_div]
  exact mul_le_mul_of_nonneg_left hd (by positivity)

/-- The bound is independent of the number of actors and of the frequency
parameter. Only the clipped distance feature pays the band scale. -/
theorem z_lip {d : Shape} {C L : ℝ} (hC : 1 ≤ C) (hL : 1 ≤ L) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {n J : ℕ} {G : Grid d n} {x : E d} {r β a : ℝ} {W : Mask d},
      GridData x r β a L G → Form G C J W →
      ∀ k y z q, |W k y q - W k z q| ≤
        B * (wh n ^ 8 + band n k / ((n:ℝ)+1)) * dist y z := by
  have hc := zero_le_one.trans hC
  have hl := zero_le_one.trans hL
  obtain ⟨R, hr, hdet⟩ := z_jac_lip d hc
  let K := max L (max C (max R 2))
  have hLK : L ≤ K := le_max_left ..
  have hCK : C ≤ K := (le_max_left ..).trans (le_max_right ..)
  have hRK : R ≤ K := (le_max_left ..).trans ((le_max_right ..).trans (le_max_right ..))
  have h2K : 2 ≤ K := (le_max_right ..).trans ((le_max_right ..).trans (le_max_right ..))
  have hK := hl.trans hLK
  refine ⟨C * (K * (C+1)), by positivity, ?_⟩
  intro n J G x r β a W hG hW k y z q
  obtain ⟨F,H,hF,_,lipH,hW⟩ := hW
  let t := band n k / ((n:ℝ)+1)
  let S := wh n ^ 8 + t
  have ht : 0 ≤ t := by unfold t band wh; positivity
  have h8 : 1 ≤ wh n ^ 8 := one_le_pow₀ (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))
  have h8S : wh n ^ 8 ≤ S := le_add_of_nonneg_right ht
  have htS : t ≤ S := le_add_of_nonneg_left (zero_le_one.trans h8)
  have h1S := h8.trans h8S
  have hKS : K ≤ K*S := le_mul_of_one_le_right hK h1S
  have hp : 0 ≤ K*S*((C+1)*dist y z) := mul_nonneg (hK.trans hKS) (by positivity)
  have hm (i : Fin J) := (hF i).dist_le y z
  have hh : dist (features G F k y q) (features G F k z q) ≤ K*S*((C+1)*dist y z) := by
    simp only [features, oldFeatures, Prod.dist_eq, dist_self, max_le_iff]
    refine ⟨hp, (dist_pi_le_iff hp).mpr ?_, (dist_pi_le_iff hp).mpr ?_,
      (dist_pi_le_iff hp).mpr ?_, (dist_pi_le_iff hp).mpr ?_⟩
    · intro i
      rw [Real.dist_eq]
      exact (hG.total_lip _ _).trans
        (mul_le_mul (mul_le_mul hLK h8S (zero_le_one.trans h8) hK) (hm i)
          dist_nonneg (hK.trans hKS))
    · intro p
      rw [dist_eq_norm]
      exact ((hF p.1).fderiv_lip _ _).trans
        (mul_le_mul (hCK.trans hKS) (hm p.2) dist_nonneg (hK.trans hKS))
    · intro p
      exact (hdet (hF p.1) _ _).trans
        (mul_le_mul (hRK.trans hKS) (hm p.2) dist_nonneg (hK.trans hKS))
    · intro p
      refine (z_near_lip n k _ _ _ _).trans ?_
      refine (mul_le_mul_of_nonneg_left (add_le_add (hm p.1) (hm p.2)) ht).trans ?_
      rw [← two_mul, ← mul_assoc, mul_comm t]
      exact mul_le_mul_of_nonneg_right (mul_le_mul h2K htS ht hK) (by positivity)
  rw [hW k y q, hW k z q]
  refine (lipH _ _).trans ((mul_le_mul_of_nonneg_left hh hc).trans_eq ?_)
  change C * (K * S * ((C + 1) * dist y z)) = C * (K * (C + 1)) * S * dist y z
  ring

end HTPair
