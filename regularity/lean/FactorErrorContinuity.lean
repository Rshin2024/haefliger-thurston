import FactorErrorSupport

/-!
# Continuity of the principal majorant and the discarded terms
-/

noncomputable section
namespace HaefligerThurston.Factor
open Coordinates Partitions Set Metric Filter
open scoped ContDiff

namespace Partitions
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {r : ℕ}

lemma chain_continuous {f g : X → X} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (v : Fin r → X) : Continuous (err g f v) := by
  have h1 := ((hg.comp hf).continuous_iteratedFDeriv (m := r) (by simp)).eval_const v
  have h2 := (hg.continuous_iteratedFDeriv (m := r) (by simp)).comp hf.continuous
  have h3 := hf.continuous_fderiv (by simp)
  have h4 := (hg.continuous_fderiv (by simp)).comp hf.continuous
  have h5 := (hf.continuous_iteratedFDeriv (m := r) (by simp)).eval_const v
  exact h1.sub ((h2.eval (continuous_pi (fun i => h3.eval_const (v i)))).add (h4.clm_apply h5))

lemma cutoff_continuous {f g : X → X} {ψ : X → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hψ : ContDiff ℝ ∞ ψ)
    (v : Fin r → X) :
    Continuous (fun x => cutoffError ψ g (f x) (fun i => fderiv ℝ f x (v i))) := by
  have ha : ContDiff ℝ ∞ (ψ • g) := hψ.smul hg
  have h1 := (ha.continuous_iteratedFDeriv (m := r) (by simp)).comp hf.continuous
  have h2 := (hg.continuous_iteratedFDeriv (m := r) (by simp)).comp hf.continuous
  have hd : Continuous (fun x i => fderiv ℝ f x (v i)) :=
    continuous_pi fun i => (hf.continuous_fderiv (by simp)).eval_const (v i)
  exact (h1.eval hd).sub ((hψ.continuous.comp hf.continuous).smul (h2.eval hd))

end Partitions

namespace Geometry.Data
variable {I : Type*} [Fintype I] [DecidableEq I]
  {a : Atlas (Space I)} {δ η ε : ℝ} {g : Space I → Space I}
  (b : Data a δ η ε g)

lemma imp_continuous (r : ℕ) (i : Fin a.m) : Continuous (b.impArray r i) := by
  have ht := (b.T_smooth i).1
  apply (PiLp.continuous_toLp 2 (fun _ : Fin r → I => Space I)).comp
  apply continuous_pi
  intro t
  exact (cutoff_continuous ht b.smooth (a.ψ_contDiff i.val) (axes t)).add
    (chain_continuous ht (b.Qs i.castSucc).1 (axes t))

lemma exp_continuous (r : ℕ) (i : Fin a.m) : Continuous (b.expArray r i) := by
  have ht := (b.T_smooth i).1
  have hg : ContDiff ℝ ∞ (a.ρ i • g) := (a.smooth i).smul b.smooth
  apply (PiLp.continuous_toLp 2 (fun _ : Fin r → I => Space I)).comp
  apply continuous_pi
  intro t
  exact (cutoff_continuous ht b.smooth (a.smooth i) (axes t)).add
    (chain_continuous ht hg (axes t))

lemma lower_continuous (r : ℕ) : Continuous (b.lower r) := by
  unfold lower
  exact continuous_const.mul (continuous_finsetSum _ (fun i _ =>
    continuous_const.mul ((b.imp_continuous r i).norm.add (b.exp_continuous r i).norm)))

lemma major_continuous (C : ℝ) (r : ℕ) : Continuous (b.major C r) := by
  unfold major
  exact continuous_const.mul (continuous_finsetSum _ (fun i _ =>
    (((a.smooth i).continuous.comp (b.T i).continuous).add continuous_const).mul
      (((components_smooth b.smooth r).continuous.comp (b.T i).continuous).norm)))

lemma major_nonneg {C : ℝ} (hc : 0 ≤ C) (r : ℕ) (x : Space I) : 0 ≤ b.major C r x := by
  have hd := b.δpos
  have he := b.εpos
  have hi := zero_le_one.trans (inflation_one a.m)
  unfold major
  apply mul_nonneg (by positivity)
  exact Finset.sum_nonneg fun _ _ =>
    mul_nonneg (add_nonneg (a.nonneg ..) (by positivity)) (norm_nonneg _)

end Geometry.Data
end HaefligerThurston.Factor
