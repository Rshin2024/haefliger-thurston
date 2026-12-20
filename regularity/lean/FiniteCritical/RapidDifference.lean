import FiniteCritical.RapidNorm

/-! A pointwise chain-rule estimate for f ∘ u − f, with one extra
derivative of the fixed chart f. -/
noncomputable section
namespace FiniteOrderTools.Rapid
open Filter Metric Topology
open scoped ContDiff
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

def drift (f : E → F) (u : Diff E) := f ∘ act u - f

lemma smooth_drift {f : E → F} (hf : ContDiff ℝ ∞ f) (u : Diff E) :
    ContDiff ℝ ∞ (drift f u) :=
  (hf.comp (smooth u)).sub hf

lemma drift_d {f : E → F} (hf : ContDiff ℝ ∞ f) (u : Diff E) :
    fderiv ℝ (drift f u) = drift (fderiv ℝ f) u +
      (fun y => ContinuousLinearMap.compL ℝ E E F ((fderiv ℝ f ∘ act u) y)
            (fderiv ℝ (move u) y)) := by
  have hf' := hf.differentiable (by simp)
  have hu := (smooth u).differentiable (by simp)
  funext x
  rw [drift, fderiv_sub (((hf.comp (smooth u)).differentiable (by simp)) _) (hf' x),
    fderiv_comp _ (hf' _) (hu x)]
  simp only [Pi.add_apply,drift,Pi.sub_apply,Function.comp_apply,move,
    fderiv_sub (hu x) differentiableAt_id, fderiv_id]
  ext v
  simp [ContinuousLinearMap.compL_apply]

def cost : ℕ → ℝ
  | 0 => 1
  | n+1 => cost n + (∑ i ∈ Finset.range (n+1), (n.choose i:ℝ)) * n.factorial

lemma cost_mono : Monotone cost := by
  apply monotone_nat_of_le_succ
  intro n;rw [cost]
  exact le_add_of_nonneg_right (by positivity)

lemma cost_nonneg (n : ℕ) : 0 ≤ cost n :=
  (show 0 ≤ cost 0 from zero_le_one).trans (cost_mono (Nat.zero_le n))

lemma bilinear {a b : ℝ} {x : E} {n : ℕ}
    {f : E → E →L[ℝ] F} {g : E → E →L[ℝ] E}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (h : At f n x a) (k : At g n x b) :
    ‖iteratedFDeriv ℝ n (fun y => ContinuousLinearMap.compL ℝ E E F (f y) (g y)) x‖ ≤
      (∑ i ∈ Finset.range (n+1), (n.choose i:ℝ))*a*b := by
  have u := (ContinuousLinearMap.compL ℝ E E F).norm_iteratedFDeriv_le_of_bilinear
    (n:=n) hf hg x (by simp)
  refine u.trans ?_
  refine (mul_le_of_le_one_left (by positivity) (ContinuousLinearMap.norm_compL_le ..)).trans ?_
  rw [Finset.sum_mul,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  have hx := Finset.mem_range.mp hi
  exact mul_le_mul (mul_le_mul_of_nonneg_left (h _ (by omega)) (by positivity))
    (k _ (Nat.sub_le _ _)) (norm_nonneg _) (mul_nonneg (by positivity) h.nonneg)

end FiniteOrderTools.Rapid
