import FiniteCritical.RapidDifference

/-! Quantitative continuity for conjugation on a convex source region.
Only derivatives on the region and its image are charged. -/
noncomputable section
namespace FiniteOrderTools.Rapid
open Filter Metric Topology
open scoped ContDiff
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {A ε : ℝ} {x : E} {D : Set E} {u : Diff E}

theorem drift_norm (n : ℕ) {f : E → F} (hf : ContDiff ℝ ∞ f)
    (hc : Convex ℝ D) (hx : x ∈ D) (hy : act u x ∈ D)
    (ha : ∀ y ∈ D, At (fderiv ℝ f) n y A)
    (hv : At (move u) n x ε) :
    ‖iteratedFDeriv ℝ n (drift f u) x‖ ≤ cost n*A*(ε+1)^n*ε := by
  have hA := (ha _ hx).nonneg
  have he := hv.nonneg
  induction n generalizing F with
  | zero =>
    rw [norm_iteratedFDeriv_zero,cost,pow_zero,one_mul,mul_one]
    exact (hc.norm_image_sub_le_of_norm_fderiv_le
      (fun y _ => hf.differentiable (by simp) y) (fun y h => (ha y h).value) hx hy).trans
      (mul_le_mul_of_nonneg_left hv.value hA)
  | succ n ih =>
    have hd := hf.fderiv_right (m := ∞) (by simp)
    have hm := (smooth_move u).fderiv_right (m := ∞) (by simp)
    have hg := hd.comp (smooth u)
    have a := ih hd (fun y h => (ha y h).next) (hv.mono (Nat.le_succ _) le_rfl)
    have b := bilinear hg hm
      (At.compose hd ((ha _ hy).mono (Nat.le_succ _) le_rfl)
        (hv.mono (Nat.le_succ _) le_rfl)) hv.next
    erw [←norm_iteratedFDeriv_fderiv, drift_d hf,
      iteratedFDeriv_add ((smooth_drift hd _).of_le (by simp))
        (((ContinuousLinearMap.compL ℝ E E F).contDiff.comp hg |>.clm_apply hm).of_le (by simp)),
      Pi.add_apply]
    apply (norm_add_le _ _).trans
    apply (add_le_add a b).trans
    rw [cost]
    let s := ∑ i ∈ Finset.range (n+1), (n.choose i:ℝ)
    have hs : 0 ≤ s := by unfold s; positivity
    have hk := cost_nonneg n
    calc
      _ = (cost n + s * n.factorial)*A*(ε+1)^n*ε := by unfold s;ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (le_add_of_nonneg_left he) (Nat.le_succ _)) (by positivity)) he

end FiniteOrderTools.Rapid
