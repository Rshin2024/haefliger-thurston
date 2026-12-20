import FiniteDirect.Order
import FiniteDirect.FastPartition
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! The first i coordinates record masses of the first i colors.
The last mass is recovered by subtraction, so the smooth cutoff
denominator is positive even outside the image of the parameter map. -/
noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteOrderTools.FiniteGerms.Fast.Grid
open scoped ContDiff Topology
open Filter

variable {i n : ℕ} (hi : i < n)

def coordinate (c : Fin (i+1)) (z : Model n) : ℝ :=
  if h : c.val < i then z ⟨c.val,h.trans hi⟩
  else 1 - ∑ j : Fin i, z ⟨j.val,j.isLt.trans hi⟩

omit [FiniteDirect.Regularity] in
lemma coord_first (j : Fin i) (z : Model n) :
    coordinate hi j.castSucc z = z ⟨j.val,j.isLt.trans hi⟩ := by
  rw [coordinate, dite_eq_left (show j.castSucc.val < i from j.isLt)]
  rfl

omit [FiniteDirect.Regularity] in
lemma coord_last (z : Model n) :
    coordinate hi (Fin.last i) z = 1 - ∑ j : Fin i, z ⟨j.val,j.isLt.trans hi⟩ := by
  rw [coordinate, dite_eq_right (show ¬ (Fin.last i).val < i from Nat.lt_irrefl _)]

omit [FiniteDirect.Regularity] in
lemma coord_sum (z : Model n) : ∑ c, coordinate hi c z = 1 := by
  rw [Fin.sum_univ_castSucc,coord_last]
  simp only [coord_first]
  ring

lemma coord_smooth (c : Fin (i+1)) : ContDiff ℝ FiniteDirect.order (coordinate hi c) := by
  unfold coordinate
  split
  · exact contDiff_piLp_apply 2
  exact contDiff_const.sub (ContDiff.sum fun _ _ => contDiff_piLp_apply 2)

def cutoff (c : Fin (i+1)) (z : Model n) : ℝ :=
  Real.smoothTransition (2*((i:ℝ)+1) * coordinate hi c z - 1)

lemma cutoff_smooth (c : Fin (i+1)) : ContDiff ℝ FiniteDirect.order (cutoff hi c) :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul (coord_smooth hi c)).sub contDiff_const)

omit [FiniteDirect.Regularity] in
lemma denominator_pos (z : Model n) : 0 < ∑ c, cutoff hi c z := by
  apply Finset.sum_pos' (fun _ _ => Real.smoothTransition.nonneg _)
  have h : ∃ c, 0 < 2*((i:ℝ)+1) * coordinate hi c z - 1 := by
    by_contra! hz
    have hs := Finset.sum_nonpos (s := Finset.univ) (fun c _ => hz c)
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, coord_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,Nat.cast_one] at hs
    linarith [Nat.cast_nonneg (α := ℝ) i]
  obtain ⟨c,hc⟩ := h
  exact ⟨c,Finset.mem_univ c, Real.smoothTransition.pos_of_pos hc⟩

def share (c : Fin (i+1)) (z : Model n) : ℝ := cutoff hi c z / ∑ d, cutoff hi d z

lemma share_smooth (c : Fin (i+1)) : ContDiff ℝ FiniteDirect.order (share hi c) :=
  (cutoff_smooth hi c).div (ContDiff.sum fun d _ => cutoff_smooth hi d)
    fun z => (denominator_pos hi z).ne'

omit [FiniteDirect.Regularity] in
lemma share_nonneg (c : Fin (i+1)) (z : Model n) : 0 ≤ share hi c z :=
  div_nonneg (Real.smoothTransition.nonneg _) (denominator_pos hi z).le

omit [FiniteDirect.Regularity] in
lemma share_sum (z : Model n) : ∑ c, share hi c z = 1 := by
  unfold share
  rw [← Finset.sum_div,div_self (denominator_pos hi z).ne']

lemma share_off (c : Fin (i+1)) {z : Model n} (h : coordinate hi c z = 0) :
    share hi c =ᶠ[𝓝 z] 0 := by
  have hc : Continuous (fun y => 2*((i:ℝ)+1) * coordinate hi c y - 1) :=
    (continuous_const.mul (coord_smooth hi c).continuous).sub continuous_const
  have ht : 2*((i:ℝ)+1) * coordinate hi c z - 1 < 0 := by rw [h]; norm_num
  filter_upwards [hc.continuousAt.eventually (gt_mem_nhds ht)] with y hy
  rw [share,cutoff,Real.smoothTransition.zero_of_nonpos (le_of_lt hy),zero_div, Pi.zero_apply]

end FiniteOrderTools.FiniteGerms.Fast.Grid
