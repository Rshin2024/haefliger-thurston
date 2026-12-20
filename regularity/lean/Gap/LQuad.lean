import Gap.LData
import Gap.LCover
import Gap.LPoint
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Positive quadrature for a compact family of Hilbert measurements

The partition and weights are chosen before the test vector. Integration
of the pointwise oscillation estimate costs exactly the length of K.
-/

noncomputable section
namespace Gap.Local

open MeasureTheory
open scoped InnerProductSpace

variable {v : ℝ → H} {δ a : ℝ}

private theorem weighted_error (c : Cover v δ) (f : ℝ → ℝ)
    (h : ∀ j t, t ∈ K → c.w j t ≠ 0 → |f t - f (c.u j)| ≤ a)
    (t : ℝ) (ht : t ∈ K) :
    |f t - ∑ j, c.w j t * f (c.u j)| ≤ a := by
  calc
    _ = |∑ j, c.w j t * (f t - f (c.u j))| := by
      simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,c.unity t ht,one_mul]
    _ ≤ ∑ j, |c.w j t * (f t - f (c.u j))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, c.w j t * a := by
      refine Finset.sum_le_sum fun j _ => ?_
      by_cases e : c.w j t = 0
      · simp [e]
      have hn := c.nonneg j t ht
      rw [abs_mul,abs_of_nonneg hn]
      exact mul_le_mul_of_nonneg_left (h j t ht e) hn
    _ = a := by rw [← Finset.sum_mul,c.unity t ht,one_mul]

private theorem integral_error (c : Cover v δ) (f : ℝ → ℝ) (hf : Continuous f)
    (h : ∀ j t, t ∈ K → c.w j t ≠ 0 → |f t - f (c.u j)| ≤ a) :
    |(∫ t in K, f t) - ∑ j, (∫ t in K, c.w j t) * f (c.u j)| ≤ a * 7 := by
  let g := fun (j : c.J) (t : ℝ) => c.w j t * f (c.u j)
  have hg (j : c.J) : ContinuousOn (g j) K := (c.continuous j).mul continuousOn_const
  have hK : IsCompact K := isCompact_Icc
  have hs : ContinuousOn (fun t => ∑ j, g j t) K :=
    continuousOn_finsetSum _ (fun j _ => hg j)
  have e : (∫ t in K, ∑ j, g j t) = ∑ j, (∫ t in K, c.w j t) * f (c.u j) := by
    rw [integral_finsetSum _ (f:=g) (fun j _ => (hg j).integrableOn_compact hK)]
    exact Finset.sum_congr rfl fun j _ => integral_mul_const _ _
  rw [← e,← integral_sub (hf.continuousOn.integrableOn_compact hK)
      (hs.integrableOn_compact hK),← Real.norm_eq_abs]
  have hvol : volume.real K = 7 := by norm_num [K,Real.volume_real_Icc]
  rw [← hvol]
  apply norm_setIntegral_le_of_norm_le_const hK.measure_lt_top
  intro t ht
  rw [Real.norm_eq_abs]
  exact weighted_error c f h t ht

theorem quadrature (v : ℝ → H) (hv : Continuous v) {ε : ℝ} (hε : 0 < ε) :
    Nonempty (Quad v ε) := by
  obtain ⟨δ,hδ,h⟩ := uniform_square v hv (show 0 < ε/7 by positivity)
  obtain ⟨c⟩ := cover v hv hδ
  refine ⟨{ J := c.J
            u := c.u
            q := fun j => ∫ t in K, c.w j t
            pos := fun j => setIntegral_nonneg measurableSet_Icc (c.nonneg j)
            approx := ?_ }⟩
  intro x
  have hc : Continuous (fun t => ⟪x,v t⟫_ℝ ^ 2) := (continuous_const.inner hv).pow 2
  apply (integral_error c _ hc (a:=ε/7*‖x‖^2) ?_).trans_eq
  · ring
  · exact fun j t ht hw => h t ht (c.u j) (c.mem j) (c.close j t ht hw) x

end Gap.Local
