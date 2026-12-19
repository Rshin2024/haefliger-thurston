import FactorByParts
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.GCongr

/-!
# Gagliardo–Nirenberg interpolation: the test power and Hölder weights

For interior derivative orders j the exponent is p = 2m/j > 2.
The test function x |x|^(p−2) is differentiable even at zero. A
three-factor weighted AM–GM estimate includes the j=1 endpoint by
using the uniform bound on the undifferentiated field.
-/

noncomputable section
namespace HaefligerThurston.Factor.GN
open Real Filter Set
open scoped Topology

def test (p x : ℝ) := x * |x| ^ (p-2)

lemma mul_test {p : ℝ} (hp : 2 < p) (x : ℝ) : x * test p x = |x| ^ p := by
  have he : |x| ^ ((2:ℝ)+(p-2)) = |x| ^ (2:ℝ) * |x| ^ (p-2) :=
    rpow_add_of_nonneg (abs_nonneg x) (by norm_num) (by linarith)
  rw [show (2:ℝ)+(p-2) = p by ring, rpow_two,sq_abs] at he
  rw [test, he]
  ring

lemma test_deriv {p : ℝ} (hp : 2 < p) (x : ℝ) :
    HasDerivAt (test p) ((p-1) * |x| ^ (p-2)) x := by
  have hq : 0 < p-2 := by linarith
  have hs : p-1-1 = p-2 := by ring
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have h : HasDerivAt (fun y : ℝ => -((-y)^(p-1))) ((p-1)*(-x)^(p-2)) x := by
      have hh := ((Real.hasDerivAt_rpow_const (x := -x) (p := p-1)
        (Or.inl (by linarith))).comp x (hasDerivAt_id x).neg).neg
      simpa only [Pi.neg_def, Function.comp_def,id_eq,hs,mul_neg_one,neg_neg] using hh
    rw [abs_of_neg hx]
    apply h.congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds hx] with y hy
    rw [test,abs_of_neg hy,show p-1=p-2+1 by ring,
      rpow_add_one (by linarith : -y ≠ 0)]
    ring
  · rw [abs_zero,zero_rpow hq.ne',mul_zero,hasDerivAt_iff_tendsto_slope_zero]
    have hc : Continuous (fun t : ℝ => |t| ^ (p-2)) :=
      continuous_id.abs.rpow_const (fun _ => Or.inr hq.le)
    have ht : Tendsto (fun t : ℝ => |t| ^ (p-2)) (𝓝[≠] 0) (𝓝 0) := by
      have h := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {(0:ℝ)}ᶜ))
      simpa only [abs_zero,zero_rpow hq.ne'] using h
    apply ht.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hn : t ≠ 0 := ht
    simp [test,inv_mul_cancel_left₀ hn]
  · rw [abs_of_pos hx,← hs]
    apply (Real.hasDerivAt_rpow_const (x := x) (p := p-1)
      (Or.inl hx.ne')).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hx] with y hy
    rw [test,abs_of_pos hy,show p-1=p-2+1 by ring,rpow_add_one hy.ne',mul_comm]

def weight (m j : ℕ) := (j:ℝ)/(2*m)
def power (m j : ℕ) := 2*(m:ℝ)/(↑(max j 1):ℝ)

lemma weight_nn (m j : ℕ) : 0 ≤ weight m j := by unfold weight; positivity

lemma power_pos {m : ℕ} (hm : 0 < m) (j : ℕ) : 0 < power m j := by
  have : (0:ℝ) < ↑(max j 1) := by exact_mod_cast (show 0 < max j 1 by omega)
  unfold power
  positivity

lemma reciprocal {m j : ℕ} (hm : 0 < m) (hj : 0 < j) :
    power m j * weight m j = 1 := by
  unfold power weight
  rw [max_eq_left hj]
  field_simp

lemma interior {m j : ℕ} (hj : 0 < j) (hj' : j < m) :
    2 < power m j ∧ power m j ≤ 2*m ∧ 0 ≤ 1-2*weight m j := by
  have hjr : (0:ℝ) < j := by positivity
  have hjm : (j:ℝ) < m := by exact_mod_cast hj'
  have hm := hjr.trans hjm
  have hj1 : (1:ℝ) ≤ j := by exact_mod_cast hj
  unfold power weight
  rw [max_eq_left hj]
  refine ⟨(lt_div_iff₀ hjr).mpr (by linarith), (div_le_iff₀ hjr).mpr ?_, ?_⟩
  · nlinarith
  · field_simp; linarith

lemma weights {m j : ℕ} (hj : 0 < j) (hj' : j < m) :
    weight m (j-1) + (1-2*weight m j) + weight m (j+1) = 1 := by
  have hm : 0 < m := hj.trans hj'
  unfold weight
  rw [Nat.cast_sub hj,Nat.cast_add,Nat.cast_one]
  field_simp; ring

lemma recover_power {m j : ℕ} (hm : 0 < m) (x : ℝ) (hx : j = 0 → |x| ≤ 1) :
    |x| ≤ (|x| ^ power m j) ^ weight m j := by
  by_cases hj : j = 0
  · simpa [weight,hj] using hx hj
  · rw [← rpow_mul (abs_nonneg _),reciprocal hm (Nat.pos_of_ne_zero hj),rpow_one]

lemma three {m j : ℕ} (hj : 0 < j) (hj' : j < m) (x y z : ℝ)
    (hx : j = 1 → |x| ≤ 1) :
    |x| * |y|^(power m j-2) * |z| ≤
      weight m (j-1) * |x|^power m (j-1) +
      (1-2*weight m j) * |y|^power m j + weight m (j+1) * |z|^power m (j+1) := by
  have hm := hj.trans hj'
  have hl := recover_power (j := j-1) hm x (fun h => hx (by omega))
  have hr := recover_power (j := j+1) hm z (by simp)
  have hmid : |y|^(power m j-2) = (|y|^power m j)^(1-2*weight m j) := by
    rw [← rpow_mul (abs_nonneg _), show power m j * (1-2*weight m j) =
      power m j-2 by linarith [reciprocal hm hj]]
  apply le_trans _ (Real.geom_mean_le_arith_mean3_weighted
    (weight_nn ..) (interior hj hj').2.2 (weight_nn ..)
    (by positivity) (by positivity) (by positivity) (weights hj hj'))
  rw [hmid]
  gcongr

end HaefligerThurston.Factor.GN
