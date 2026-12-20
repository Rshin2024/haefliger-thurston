import Family.RDiff
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.Ring

/-! An integrated curl estimate using finite differences.

The integration by parts step translates the compactly supported factor.
The two mixed differences of the first factor cancel exactly, leaving
only first differences of the Lipschitz weight. -/
noncomputable section
namespace HTFamily
open MeasureTheory Filter
open scoped ContDiff Topology

variable {d : ℕ}

namespace Curl

private lemma mul_integrable {B g : Scalar d} (hB : Continuous B)
    (hc : HasCompactSupport B) (hg : Continuous g) :
    Integrable (fun x => g x * B x) :=
  (hg.mul hB).integrable_of_hasCompactSupport (HasCompactSupport.mul_left hc)

/-- Move a backward difference onto the other factor, by translation. -/
private lemma backward {B g : Scalar d} (hB : Continuous B)
    (hc : HasCompactSupport B) (hg : Continuous g) (a : E d) (t : ℝ) :
    (∫ x, g x * ((B (x - a) - B x) / (-t))) =
      ∫ x, ((g (x + a) - g x) / (-t)) * B x := by
  have hi := mul_integrable hB hc hg
  have hp : Integrable (fun x => g (x + a) * B x) :=
    mul_integrable hB hc (hg.comp (continuous_id.add continuous_const))
  have hm : Integrable (fun x => g x * B (x - a)) := by
    have h := (measurePreserving_add_right (volume : Measure (E d)) (-a)
      ).integrable_comp_of_integrable hp
    change Integrable (fun x => g (x + -a + a) * B (x + -a)) at h
    simpa only [← sub_eq_add_neg, sub_add_cancel] using h
  have shift : (∫ x, g x * B (x - a)) = ∫ x, g (x + a) * B x := by
    simpa only [sub_add_cancel] using
      (integral_sub_right_eq_self (μ := volume) (fun x : E d => g (x + a) * B x) a)
  calc
    _ = ∫ x, (g x * B (x - a) - g x * B x) / (-t) := by
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by ring
    _ = ∫ x, (g (x + a) * B x - g x * B x) / (-t) := by
      rw [integral_div, integral_div, integral_sub hm hi, integral_sub hp hi, shift]
    _ = _ := by
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by ring

private lemma weight_continuous {w : Scalar d} {L : ℝ} (hL : 0 ≤ L)
    (hw : ∀ x y, |w x - w y| ≤ L * dist x y) : Continuous w := by
  have h : LipschitzWith ⟨L, hL⟩ w := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Real.dist_eq]
    exact hw x y
  exact h.continuous

/-- The mixed difference cancels before estimating the two weight errors. -/
private lemma commuted_bound {M L t : ℝ} {w U V : Scalar d} {a b : E d}
    (ht : 0 < t) (hL : 0 ≤ L)
    (hw : ∀ x y, |w x - w y| ≤ L * dist x y)
    (ha : ‖a‖ ≤ t) (hb : ‖b‖ ≤ t)
    (hU : ∀ x, |U x| ≤ M) (hV : ∀ x, |V x| ≤ M)
    (hcomm : ∀ x, U (x + b) - U x = V (x + a) - V x) (x : E d) :
    |(w (x + b) * U (x + b) - w x * U x) / (-t) -
      (w (x + a) * V (x + a) - w x * V x) / (-t)| ≤ 2 * M * L := by
  have lip (v : E d) (hv : ‖v‖ ≤ t) : |w (x + v) - w x| ≤ L * t := by
    have h := hw (x + v) x
    rw [dist_eq_norm, add_sub_cancel_left] at h
    exact h.trans (mul_le_mul_of_nonneg_left hv hL)
  have cancel :
      w (x + b) * U (x + b) - w x * U x - (w (x + a) * V (x + a) - w x * V x) =
      (w (x + b) - w x) * U (x + b) - (w (x + a) - w x) * V (x + a) := by
    calc
      _ = (w (x + b) - w x) * U (x + b) - (w (x + a) - w x) * V (x + a) +
        w x * ((U (x + b) - U x) - (V (x + a) - V x)) := by ring
      _ = _ := by rw [hcomm x, sub_self, mul_zero, add_zero]
  rw [← sub_div, cancel, abs_div, abs_neg, abs_of_pos ht, div_le_iff₀ ht]
  apply (abs_sub _ _).trans
  rw [abs_mul, abs_mul]
  have hLt := mul_nonneg hL ht.le
  calc
    _ ≤ L * t * M + L * t * M :=
      add_le_add (mul_le_mul (lip b hb) (hU _) (abs_nonneg _) hLt)
        (mul_le_mul (lip a ha) (hV _) (abs_nonneg _) hLt)
    _ = _ := by ring

/-- Integrated discrete curl bound for a commuting pair of differences. -/
private lemma discrete {M L t : ℝ} {w U V B : Scalar d} {a b : E d}
    (ht : 0 < t) (hL : 0 ≤ L)
    (hw : ∀ x y, |w x - w y| ≤ L * dist x y)
    (ha : ‖a‖ ≤ t) (hb : ‖b‖ ≤ t)
    (hU : ∀ x, |U x| ≤ M) (hV : ∀ x, |V x| ≤ M)
    (hcomm : ∀ x, U (x + b) - U x = V (x + a) - V x)
    (hUc : Continuous U) (hVc : Continuous V)
    (hB : Continuous B) (hc : HasCompactSupport B) :
    |(∫ x, w x * U x * ((B (x - b) - B x) / (-t))) -
     (∫ x, w x * V x * ((B (x - a) - B x) / (-t)))| ≤
      2 * M * L * ∫ x, |B x| := by
  have hwu : Continuous (fun x => w x * U x) := (weight_continuous hL hw).mul hUc
  have hwv : Continuous (fun x => w x * V x) := (weight_continuous hL hw).mul hVc
  have hi {g : Scalar d} (hg : Continuous g) (v : E d) :
      Integrable (fun x => ((g (x + v) - g x) / (-t)) * B x) :=
    mul_integrable hB hc (((hg.comp (continuous_id.add continuous_const)).sub hg).div_const _)
  rw [backward hB hc hwu, backward hB hc hwv,
    ← integral_sub (hi hwu b) (hi hwv a), ← integral_const_mul, ← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le ((hB.integrable_of_hasCompactSupport hc).abs.const_mul _)
  apply Eventually.of_forall
  intro x
  rw [Real.norm_eq_abs, ← sub_mul, abs_mul]
  exact mul_le_mul_of_nonneg_right (commuted_bound ht hL hw ha hb hU hV hcomm x) (abs_nonneg _)

/-- The forward differences commute, so the discrete bound applies. -/
lemma fdq_bound [NeZero d] {f B w : Scalar d} {M L : ℝ}
    (hf : ContDiff ℝ 1 f) (hB : ContDiff ℝ 1 B) (hc : HasCompactSupport B)
    (hM : 0 ≤ M) (hL : 0 ≤ L) (hdf : ∀ x, ‖fderiv ℝ f x‖ ≤ M)
    (hw : ∀ x y, |w x - w y| ≤ L * dist x y) (j k : I d)
    {t : ℝ} (ht : 0 < t) :
    |(∫ x, w x * fdq f j t x * fdq B k (-t) x) -
     (∫ x, w x * fdq f k t x * fdq B j (-t) x)| ≤
      2 * M * L * ∫ x, |B x| := by
  have hd (i : I d) : ‖t • basis i‖ ≤ t := by
    simp [norm_smul, basis, abs_of_pos ht]
  have commute (x : E d) :
      fdq f j t (x + t • basis k) - fdq f j t x =
      fdq f k t (x + t • basis j) - fdq f k t x := by
    unfold fdq
    rw [add_right_comm x (t • basis k) (t • basis j)]
    ring
  have e := discrete ht hL hw (hd j) (hd k)
    (abs_fdq_le hf hM hdf j ht) (abs_fdq_le hf hM hdf k ht) commute
    (fdq_continuous hf.continuous j t) (fdq_continuous hf.continuous k t) hB.continuous hc
  simpa only [fdq, neg_smul, sub_eq_add_neg] using e

end Curl

/-- The integral of the weighted skew product of the two gradients is
controlled by the Lipschitz constant of the weight and the primitive in L¹.
No second derivative of either function, or derivative of the weight,
is required. -/
theorem integral_curl_le [NeZero d] {f B w : Scalar d} {M L : ℝ}
    (hf : ContDiff ℝ 1 f) (hB : ContDiff ℝ 1 B) (hc : HasCompactSupport B)
    (hM : 0 ≤ M) (hL : 0 ≤ L) (hdf : ∀ x, ‖fderiv ℝ f x‖ ≤ M)
    (hw : ∀ x y, |w x - w y| ≤ L * dist x y) (j k : I d) :
    |∫ x, w x * (fderiv ℝ f x (basis j) * fderiv ℝ B x (basis k) -
                    fderiv ℝ f x (basis k) * fderiv ℝ B x (basis j))| ≤
      2 * M * L * ∫ x, |B x| := by
  have hi (a b : I d) :
      Integrable (fun x => w x * fderiv ℝ f x (basis a) * fderiv ℝ B x (basis b)) := by
    have hs : HasCompactSupport (fun x => fderiv ℝ B x (basis b)) :=
      (hc.fderiv ℝ).comp_left (g := fun T : E d →L[ℝ] ℝ => T (basis b)) rfl
    exact Curl.mul_integrable ((hB.continuous_fderiv (by simp)).eval_const _) hs
      ((Curl.weight_continuous hL hw).mul ((hf.continuous_fderiv (by simp)).eval_const _))
  simp_rw [mul_sub, ← mul_assoc]
  rw [integral_sub (hi j k) (hi k j)]
  have lim := tendsto_integral_fdq hf hB hc hM hL hdf hw
  apply le_of_tendsto ((lim j k).sub (lim k j)).abs
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact Curl.fdq_bound hf hB hc hM hL hdf hw j k ht

end HTFamily

