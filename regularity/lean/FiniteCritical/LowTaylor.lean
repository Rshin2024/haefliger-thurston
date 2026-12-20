import FiniteCritical.LowSmooth
import FiniteCritical.Calculus
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! A second-order Taylor remainder with the inner map controlled through the requested order. -/
noncomputable section
namespace Critical.Low
open FiniteOrderTools.Rapid MeasureTheory Metric
open scoped ContDiff

variable {E F U V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {n : ℕ} {a b : ℝ} {f : E → F}

lemma pair_size (L : U →L[ℝ] V →L[ℝ] F) (hL : ‖L‖ ≤ 1)
    {u : E → U} {v : E → V} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (su : Size u n a) (sv : Size v n b) :
    Size (fun x => L (u x) (v x)) n ((2:ℝ)^n * a * b) := by
  have ha := (su 0).nonneg
  have hb := (sv 0).nonneg
  intro x i hi
  apply (L.norm_iteratedFDeriv_le_of_bilinear (n:=i) hu hv x (by simp)).trans
  refine (mul_le_of_le_one_left (by positivity) hL).trans ?_
  let c := ∑ j ∈ Finset.range (i+1), (i.choose j:ℝ)
  have h : c ≤ (2:ℝ)^n := by
    simp only [c, ← Nat.cast_sum, Nat.sum_range_choose]
    exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) hi
  refine le_trans (b:=c*a*b) ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h ha) hb)
  unfold c
  rw [Finset.sum_mul,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j hj
  have hj' := Finset.mem_range.mp hj
  exact mul_le_mul (mul_le_mul_of_nonneg_left (su x j (by omega)) (by positivity))
    (sv x _ ((Nat.sub_le _ _).trans hi)) (norm_nonneg _) (by positivity)

def rem (f : E → F) (u : Diff E) (x : E) :=
  drift f u x - fderiv ℝ f x (move u x)

variable {u : Diff E}

lemma rem_smooth (hf : ContDiff ℝ ∞ f) (u : Diff E) : ContDiff ℝ ∞ (rem f u) :=
  (smooth_drift hf u).sub ((hf.fderiv_right (m:=∞) (by simp)).clm_apply (smooth_move u))

lemma rem_d (hf : ContDiff ℝ ∞ f) (u : Diff E) :
    fderiv ℝ (rem f u) = rem (fderiv ℝ f) u +
      (fun x => ContinuousLinearMap.compL ℝ E E F (drift (fderiv ℝ f) u x)
        (fderiv ℝ (move u) x)) := by
  have hd := hf.fderiv_right (m:=∞) (by simp)
  have hu := smooth_move u
  have he : rem f u = drift f u - (fun x => fderiv ℝ f x (move u x)) := rfl
  funext x
  have hs := (hf.contDiffAt (x:=x)).isSymmSndFDerivAt (by simp)
  rw [he, fderiv_sub ((smooth_drift hf u).differentiable (by simp) x)
    ((hd.clm_apply hu).differentiable (by simp) x),drift_d hf,
    fderiv_clm_apply (hd.differentiable (by simp) x) (hu.differentiable (by simp) x)]
  apply ContinuousLinearMap.ext
  intro v
  simp only [Pi.add_apply, rem, add_apply, sub_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.compL_apply, drift, Pi.sub_apply, Function.comp_apply]
  rw [hs.eq]
  abel

/-- Integral form of the error on a single affine segment. -/
theorem ray_remainder [CompleteSpace F] (hf : ContDiff ℝ ∞ f) (x z : E) :
    f (x+z) - f x - fderiv ℝ f x z =
    ∫ t in (0:ℝ)..1, (1-t) • fderiv ℝ (fderiv ℝ f) (x+t • z) z z := by
  let c := fun t : ℝ => x + t • z
  let L := (ContinuousLinearMap.apply ℝ F) z
  let q := fun t : ℝ => f (c t) + (1-t) • fderiv ℝ f (c t) z
  let e := fun t : ℝ => (1-t) • fderiv ℝ (fderiv ℝ f) (c t) z z
  have hd := hf.fderiv_right (m:=∞) (by simp)
  have hc (t : ℝ) : HasDerivAt c z t := by
    simpa only [id_eq,one_smul] using ((hasDerivAt_id t).smul_const z).const_add x
  have hq (t : ℝ) : HasDerivAt q (e t) t := by
    have h₁ := ((hf.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt t (hc t)
    have h₂ := ((hd.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt t (hc t)
    have h₃ := L.hasFDerivAt.comp_hasDerivAt t h₂
    have h₄ := h₁.add (((hasDerivAt_id t).const_sub 1).smul h₃)
    convert! h₄ using 1
    simp only [e, L, Function.comp_apply, ContinuousLinearMap.apply_apply,
      neg_smul, one_smul]
    abel
  have he : Continuous e := by
    have hdd := hd.continuous_fderiv (by simp)
    unfold e c
    fun_prop
  have hr := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=1)
    (fun t _ => hq t) (he.intervalIntegrable _ _)
  change _ = ∫ t in (0:ℝ)..1, e t
  rw [hr]
  simp only [q,c,one_smul,zero_smul,sub_self,sub_zero,add_zero]
  abel

lemma rem_integral [CompleteSpace F] (hf : ContDiff ℝ ∞ f) (u : Diff E) (x : E) :
    rem f u x = ∫ t in (0:ℝ)..1,
      (1-t) • fderiv ℝ (fderiv ℝ f) (x+t • move u x) (move u x) (move u x) := by
  rw [← ray_remainder hf x (move u x)]
  have e : x + move u x = act u x := add_sub_cancel _ _
  rw [e]
  rfl

variable [CompleteSpace F]

lemma rem_point (hf : ContDiff ℝ ∞ f) (s : Size (fderiv ℝ (fderiv ℝ f)) n a)
    (h : Size (move u) n b) (x : E) : ‖rem f u x‖ ≤ a*b^2 := by
  have ha := (s 0).nonneg
  have hb := (h 0).nonneg
  rw [rem_integral hf u x]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C:=a*b^2) ?_).trans_eq (by simp)
  intro t ht
  rw [Set.uIoc_of_le zero_le_one] at ht
  let B := fderiv ℝ (fderiv ℝ f) (x+t • move u x)
  have h₁ : ‖B (move u x)‖ ≤ a*b := (B.le_opNorm _).trans
    (mul_le_mul (s _).value (h x).value (norm_nonneg _) ha)
  rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht.2)]
  refine (mul_le_of_le_one_left (norm_nonneg _) (by linarith [ht.1])).trans ?_
  rw [sq,← mul_assoc]
  exact ((B _).le_opNorm _).trans
    (mul_le_mul h₁ (h x).value (norm_nonneg _) (by positivity))

def taylorCost : ℕ → ℝ
  | 0 => 1
  | k+1 => taylorCost k + 2^k * (Calculus.cost k + 1)

lemma taylorCost_ge (k : ℕ) : 1 ≤ taylorCost k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    have h := Calculus.cost_nonneg k
    rw [taylorCost]
    exact ih.trans (le_add_of_nonneg_right (by positivity))

theorem rem_size (hf : ContDiff ℝ ∞ f) (s : Size (fderiv ℝ (fderiv ℝ f)) n a)
    (h : Size (move u) n b) (hb : b ≤ 1) :
    Size (rem f u) n (taylorCost n*a*b^2) := by
  induction n generalizing F with
  | zero =>
    intro x i hi
    rw [show i=0 by omega,norm_iteratedFDeriv_zero,taylorCost,one_mul]
    exact rem_point hf s h _
  | succ n ih =>
    have hd := hf.fderiv_right (m:=∞) (by simp)
    have hm := (smooth_move u).fderiv_right (m:=∞) (by simp)
    apply raise
    · intro x
      exact (rem_point hf s h x).trans (mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_left (s 0).nonneg (taylorCost_ge _)) (sq_nonneg _))
    rw [rem_d hf]
    have t := ih hd (lower s) (grow h (Nat.le_succ _) le_rfl)
    have w : Size (drift (fderiv ℝ f) u) n ((Calculus.cost n+1)*a*b) :=
      Calculus.drift (hd.of_le (by simp)) ((smooth u).of_le (by simp))
        (grow s (Nat.le_succ _) le_rfl) (grow h (Nat.le_succ _) le_rfl) hb
    let L := ContinuousLinearMap.compL ℝ E E F
    have q := pair_size L (ContinuousLinearMap.norm_compL_le ..)
      (smooth_drift hd u) hm w (lower h)
    have hq := (L.contDiff.comp (smooth_drift hd u)).clm_apply hm
    intro x
    exact ((t x).add (rem_smooth hd u) hq (q x)).mono le_rfl
      (by rw [taylorCost]; exact le_of_eq (by ring))

end Critical.Low
