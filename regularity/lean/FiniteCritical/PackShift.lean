import FiniteCritical.PackScale
import FiniteCritical.FactorLocal
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.GroupTheory.Perm.Basic

/-!
# A smooth shift on the geometric slots

A sufficiently small contraction of a closed ball extends by a fixed smooth
cutoff, using the small-perturbation inverse theorem. A finite power realizes
any prescribed ratio in (0,1]. This avoids a flow existence assumption.
-/

noncomputable section
namespace Critical.Pack
open Equiv Metric Set
open scoped ContDiff NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a l R p : ℝ} {z : E} {T : Perm E}

theorem pow_regular (h : ContDiff ℝ ∞ (T : E → E)) (m : ℕ) :
    ContDiff ℝ ∞ (T^m : Perm E) := by
  induction m with
  | zero => rw [pow_zero]; exact contDiff_id
  | succ m ih =>
    rw [pow_succ']
    exact h.comp ih

omit [NormedSpace ℝ E] [NormedAddCommGroup E] in
theorem pow_fixed {x : E} (h : T x = x) (m : ℕ) : (T^m) x = x := by
  induction m with
  | zero => rw [pow_zero]; rfl
  | succ m ih => rw [pow_succ', Perm.mul_apply, ih, h]

theorem pow_affine (ha : 0 < a) (ha' : a ≤ 1)
    (h : ∀ x ∈ closedBall z R, T x = z + a • (x-z))
    (m : ℕ) (x : E) (hx : x ∈ closedBall z R) :
    (T^m) x = z + a^m • (x-z) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have he : (T^m) x ∈ closedBall z R := by
      rw [ih, mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (pow_pos ha _).le]
      exact (mul_le_of_le_one_left (norm_nonneg _)
        (pow_le_one₀ ha.le ha')).trans (by rwa [mem_closedBall,dist_eq_norm] at hx)
    rw [pow_succ', Perm.mul_apply, h _ he, ih, add_sub_cancel_left, smul_smul, pow_succ']

/-- A positive root as close to 1 as desired. -/
theorem near_root (hl : 0 < l) (hl' : l ≤ 1) {d : ℝ} (hd : 0 < d) :
    ∃ (m : ℕ) (a : ℝ), 0 < a ∧ a ≤ 1 ∧ 1-a ≤ d ∧ a^m = l := by
  let b := 1 - min d (1/2)
  have hb : 0 < b := by unfold b; linarith [min_le_right d (1/2:ℝ)]
  have hb' : b < 1 := by
    have hm : 0 < min d (1/2:ℝ) := by positivity
    unfold b
    linarith
  obtain ⟨m,hm⟩ := exists_pow_lt_of_lt_one hl hb'
  have hi : l ∈ Icc (b^m) ((1:ℝ)^m) := ⟨hm.le,by rwa [one_pow]⟩
  obtain ⟨a,ha,he⟩ := intermediate_value_Icc hb'.le
    ((continuous_id.pow m : Continuous (fun x : ℝ => x^m)).continuousOn) hi
  exact ⟨m,a,hb.trans_le ha.1, ha.2, by
    have h := ha.1
    unfold b at h
    linarith [min_le_left d (1/2:ℝ)], he⟩

theorem exists_ratio (p : ℝ) (hp : p < 1) (r : ℕ) :
    ∃ l : ℝ, 0 < l ∧ l < 1 ∧ p < l^(r-1) := by
  let g := fun x : ℝ => x^(r-1)
  have hg : Continuous g := continuous_id.pow _
  have h : {x : ℝ | 0 < x ∧ p < g x} ∈ nhds (1:ℝ) :=
    (isOpen_Ioi.inter (isOpen_lt (continuous_const (y:=p)) hg)).mem_nhds
      ⟨show (0:ℝ) < 1 from zero_lt_one, by simpa [g] using hp⟩
  have hh : {x : ℝ | 0 < x ∧ p < g x} ∩ Iio 1 ∈ nhdsWithin (1:ℝ) (Iio 1) :=
    Filter.inter_mem (mem_nhdsWithin_of_mem_nhds h) self_mem_nhdsWithin
  obtain ⟨l,hl,hl'⟩ := Filter.nonempty_of_mem hh
  exact ⟨l,hl.1,hl',hl.2⟩

variable [FiniteDimensional ℝ E] [Nontrivial E]

theorem smooth_contraction (hl : 0 < l) (hl' : l ≤ 1) (z : E) (hR : 0 < R) :
    ∃ T : Perm E, ContDiff ℝ ∞ (T : E → E) ∧ ContDiff ℝ ∞ (T.symm : E → E) ∧
      (∀ x ∈ closedBall z R, T x = chart z l hl x) ∧
      (∀ x ∉ closedBall z (R+1), T x = x) := by
  let φ : ContDiffBump z := ⟨R, R+1, hR, by linarith⟩
  let u := fun x : E => φ x • (z-x)
  have hu : ContDiff ℝ ∞ u := φ.contDiff.smul (contDiff_const.sub contDiff_id)
  have hc : HasCompactSupport u :=
    HasCompactSupport.smul_right (f' := fun x => z-x) φ.hasCompactSupport
  obtain ⟨M,hM⟩ := (hc.fderiv ℝ).exists_bound_of_continuous (hu.continuous_fderiv (by simp))
  have hm : 0 ≤ M := (norm_nonneg _).trans (hM z)
  obtain ⟨n,a,ha,ha',hd,he⟩ := near_root hl hl' (show 0 < 1/(M+1) by positivity)
  have hδ : 0 ≤ 1-a := sub_nonneg.mpr ha'
  let K : ℝ≥0 := ⟨(1-a)*M,by positivity⟩
  have hK : K < 1 := by
    rw [← NNReal.coe_lt_coe,NNReal.coe_one]
    change (1-a)*M < 1
    by_cases h : 1-a = 0
    · simp [h]
    · linarith [(le_div_iff₀ (by positivity : 0 < M+1)).mp hd, lt_of_le_of_ne hδ (Ne.symm h)]
  have hbound : ∀ x, ‖fderiv ℝ ((1-a) • u) x‖₊ ≤ K := by
    intro x
    rw [← NNReal.coe_le_coe,coe_nnnorm,fderiv_const_smul (hu.differentiable (by simp) x),
      norm_smul,Real.norm_of_nonneg hδ]
    exact mul_le_mul_of_nonneg_left (hM x) hδ
  obtain ⟨e,hf,hg,hgi⟩ := FiniteOrderTools.Factor.perturbation
    (u:=(1-a) • u) (contDiff_const.smul hu) hK hbound
  let B : Perm E := e.toEquiv
  have h1 : ∀ x ∈ closedBall z R, B x = z + a • (x-z) := by
    intro x hx
    have hφ : φ x = 1 := φ.one_of_mem_closedBall hx
    change e x = _
    rw [hf,Pi.smul_apply,show u x = z-x from by simp [u,hφ]]
    module
  have h2 : ∀ x ∉ closedBall z (R+1), B x = x := by
    intro x hx
    have hφ : φ x = 0 := φ.zero_of_le_dist (le_of_not_ge (mt mem_closedBall.mpr hx))
    change e x = _
    simp [hf,u,hφ]
  refine ⟨B^n, pow_regular (T:=B) hg _, ?_, ?_, fun x hx => pow_fixed (h2 x hx) _⟩
  · change ContDiff ℝ ∞ (⇑((B^n)⁻¹))
    rw [← inv_pow]
    exact pow_regular (T:=B⁻¹) hgi n
  · intro x hx
    rw [pow_affine ha ha' h1 n x hx, he, chart_apply]

theorem smooth_shift (hl : 0 < l) (hl' : l ≤ 1) (z : E) (hR : 0 ≤ R) :
    ∃ T : Perm E, ContDiff ℝ ∞ (T : E → E) ∧ ContDiff ℝ ∞ (T.symm : E → E) ∧
      (∀ j x, x ∈ closedBall (0:E) R → T (frame z l hl j x) = frame z l hl (j+1) x) ∧
      (∀ x ∉ closedBall z (‖z‖+R+1+1), T x = x) := by
  obtain ⟨T,hT,hTi,hi,ho⟩ := smooth_contraction hl hl' z
    (show 0 < ‖z‖+R+1 by positivity)
  refine ⟨T,hT,hTi,?_,ho⟩
  intro j x hx
  have h := slot_subset hl hl' hR z j (show frame z l hl j x ∈ slot z l hl R j from ⟨_,hx,rfl⟩)
  rw [hi _ (closedBall_subset_closedBall (le_add_of_nonneg_right zero_le_one) h),
    frame_succ]

end Critical.Pack
