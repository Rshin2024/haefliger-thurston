import FactorChain
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Removing the leading displacement derivative from a cutoff product

Subtract the value of the cutoff at the point before applying Leibniz's
inequality. This removes the only top derivative of the displacement
and leaves the remaining orders bounded by r−1.
-/

noncomputable section
namespace HaefligerThurston.Factor.Partitions
open scoped ContDiff

variable {r : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {g : X → X} {ψ : X → ℝ}

lemma id_zero (hr : 1 < r) (x : X) (v : Fin r → X) :
    iteratedFDeriv ℝ r id x v = 0 := by
  cases r with
  | zero => omega
  | succ n =>
    rw [iteratedFDeriv_succ_apply_right]
    simp only [fderiv_id, iteratedFDeriv_const_of_ne (by omega : n ≠ 0), Pi.zero_apply,
      zero_apply]

lemma add_top {f : X → X} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x : X)
    (v : Fin r → X) :
    iteratedFDeriv ℝ r (f+g) x v = iteratedFDeriv ℝ r f x v + iteratedFDeriv ℝ r g x v := by
  rw [iteratedFDeriv_add_apply (hf.contDiffAt.of_le (by simp)) (hg.contDiffAt.of_le (by simp)),
    add_apply]

lemma scale_top (c : ℝ) (hg : ContDiff ℝ ∞ g) (x : X) (v : Fin r → X) :
    iteratedFDeriv ℝ r (c • g) x v = c • iteratedFDeriv ℝ r g x v := by
  rw [iteratedFDeriv_const_smul_apply (hg.contDiffAt.of_le (by simp)), smul_apply]

def cutoffError (ψ : X → ℝ) (g : X → X) (x : X) (v : Fin r → X) :=
  iteratedFDeriv ℝ r (ψ • g) x v - ψ x • iteratedFDeriv ℝ r g x v

lemma cutoff_bound (hc : ContDiff ℝ ∞ ψ) (hg : ContDiff ℝ ∞ g)
    (x : X) (v : Fin r → X) :
    ‖cutoffError ψ g x v‖ ≤
      (∑ i ∈ Finset.range r, (r.choose (i+1) : ℝ) *
        ‖iteratedFDeriv ℝ (i+1) ψ x‖ * ‖iteratedFDeriv ℝ (r-(i+1)) g x‖) *
      ∏ i, ‖v i‖ := by
  let a := ψ - fun _ : X => ψ x
  have ha : ContDiff ℝ ∞ a := hc.sub contDiff_const
  have he : a • g = ψ • g - ψ x • g := by funext y; simp [a,sub_smul]
  have he' : cutoffError ψ g x v = iteratedFDeriv ℝ r (a • g) x v := by
    have h1 : ContDiff ℝ ∞ (ψ • g) := hc.smul hg
    have h2 : ContDiff ℝ ∞ (ψ x • g) := hg.const_smul _
    rw [he, iteratedFDeriv_sub_apply (h1.contDiffAt.of_le (by simp))
      (h2.contDiffAt.of_le (by simp)), sub_apply, scale_top _ hg]
    rfl
  have hder (i : ℕ) : iteratedFDeriv ℝ (i+1) a x = iteratedFDeriv ℝ (i+1) ψ x := by
    have hh : ContDiff ℝ ∞ (fun _ : X => ψ x) := contDiff_const
    unfold a
    rw [iteratedFDeriv_sub_apply (hc.contDiffAt.of_le (by simp))
      (hh.contDiffAt.of_le (by simp)), iteratedFDeriv_const_of_ne (Nat.succ_ne_zero _),
      Pi.zero_apply, sub_zero]
  have hb := norm_iteratedFDeriv_smul_le ha hg x (n := r) (by simp)
  rw [Finset.sum_range_succ',norm_iteratedFDeriv_zero,
    show a x = 0 by simp [a],norm_zero,mul_zero,zero_mul,add_zero] at hb
  simp_rw [hder] at hb
  rw [he']
  exact ContinuousMultilinearMap.le_of_opNorm_le hb v

end HaefligerThurston.Factor.Partitions
