import FiniteCritical.FactorLocal
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.Module

/-!
# Compact smooth contraction relative to the unit ball

Use a small perturbation of time times space to obtain jointly smooth
time slices, including their inverses. The radial multiplier is one on
the protected ball. On the outside annulus it is a fixed factor below one.
Iteration therefore handles arbitrarily large finite input radii.
The small-step and slice constructions adapt ShiftCompression.lean.
-/

noncomputable section
namespace Critical.Calculus

open Equiv Metric Set
open scoped ContDiff NNReal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Compact support uniform in time, with jointly smooth forward and inverse actions. -/
structure SmoothIsotopy (s : ℝ) (p : ℝ → Perm E) : Prop where
  initial : p 0 = 1
  outside : ∀ t x, s < ‖x‖ → p t x = x
  forward : ContDiff ℝ ∞ (fun q : ℝ × E => p q.1 q.2)
  inverse : ContDiff ℝ ∞ (fun q : ℝ × E => (p q.1).symm q.2)

variable {s : ℝ} {p q : ℝ → Perm E}

theorem SmoothIsotopy.one (s : ℝ) : SmoothIsotopy s (fun _ => (1 : Perm E)) :=
  ⟨rfl, fun _ _ _ => rfl, contDiff_snd, contDiff_snd⟩

theorem SmoothIsotopy.mul (hp : SmoothIsotopy s p) (hq : SmoothIsotopy s q) :
    SmoothIsotopy s (fun t => p t * q t) where
  initial := by rw [hp.initial, hq.initial, one_mul]
  outside t x hx := by rw [Perm.mul_apply, hq.outside _ _ hx, hp.outside _ _ hx]
  forward := hp.forward.comp (contDiff_fst.prodMk hq.forward)
  inverse := hq.inverse.comp (contDiff_fst.prodMk hp.inverse)

theorem SmoothIsotopy.pow (hp : SmoothIsotopy s p) (m : ℕ) :
    SmoothIsotopy s (fun t => p t ^ m) := by
  induction m with
  | zero => simpa only [pow_zero] using (SmoothIsotopy.one (E := E) s)
  | succ m ih => simpa only [pow_succ] using ih.mul hp

theorem SmoothIsotopy.regular (hp : SmoothIsotopy s p) (t : ℝ) :
    ContDiff ℝ ∞ (p t : E → E) :=
  hp.forward.comp (contDiff_const.prodMk contDiff_id)

theorem SmoothIsotopy.back (hp : SmoothIsotopy s p) (t : ℝ) :
    ContDiff ℝ ∞ ((p t).symm : E → E) :=
  hp.inverse.comp (contDiff_const.prodMk contDiff_id)

private theorem small_step [CompleteSpace E] [Nontrivial E] {u : E → E}
    (hu : ContDiff ℝ ∞ u) (hk : HasCompactSupport u) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∃ A : E ≃ₜ E,
      (∀ x, A x = x + δ • u x) ∧ ContDiff ℝ ∞ (⇑A) ∧ ContDiff ℝ ∞ (⇑A.symm) := by
  obtain ⟨M,hM⟩ := (hk.fderiv ℝ).exists_bound_of_continuous (hu.continuous_fderiv (by simp))
  have h₀ := (norm_nonneg _).trans (hM 0)
  let δ := 1 / (M+2)
  have hd : 0 < δ := by unfold δ; positivity
  have hd' : δ < 1 := (div_lt_one (by positivity : 0 < M+2)).mpr (by linarith)
  let K : ℝ≥0 := ⟨δ*M,by positivity⟩
  have hK : K < 1 := by
    rw [← NNReal.coe_lt_coe,NNReal.coe_one]
    change δ*M < 1
    have he : δ*(M+2) = 1 := div_mul_cancel₀ _ (by positivity)
    linarith
  have hb : ∀ x, ‖fderiv ℝ (δ • u) x‖₊ ≤ K := by
    intro x
    rw [← NNReal.coe_le_coe,coe_nnnorm,fderiv_const_smul (hu.differentiable (by simp) x),
      norm_smul,Real.norm_of_nonneg hd.le]
    exact mul_le_mul_of_nonneg_left (hM x) hd.le
  exact ⟨δ,hd,hd',FiniteOrderTools.Factor.perturbation (u := δ • u) (contDiff_const.smul hu) hK hb⟩

private def slice (A : ℝ × E ≃ₜ ℝ × E) (ht : ∀ q, (A q).1 = q.1) (t : ℝ) : Perm E where
  toFun x := (A (t,x)).2
  invFun x := (A.symm (t,x)).2
  left_inv x := by
    have he : (t,(A (t,x)).2) = A (t,x) := Prod.ext (ht (t,x)).symm rfl
    dsimp only
    rw [he,A.symm_apply_apply]
  right_inv x := by
    have hf := ht (A.symm (t,x))
    rw [A.apply_symm_apply] at hf
    have he : (t,(A.symm (t,x)).2) = A.symm (t,x) := Prod.ext hf rfl
    dsimp only
    rw [he,A.apply_symm_apply]

variable [FiniteDimensional ℝ E]

/-- The time-one map is an exact homothety on the transition-free annulus. -/
theorem radial_step (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {r s L : ℝ} (hr : 0 < r) (hs : r < s) (hL : 1 ≤ L) :
    ∃ (p : ℝ → Perm E) (ρ : ℝ), SmoothIsotopy (L+1) p ∧ 0 < ρ ∧ ρ < 1 ∧
      (∀ t x, ‖x‖ ≤ r → p t x = x) ∧
      (∀ x, ∃ q : ℝ, 0 < q ∧ q ≤ 1 ∧ p 1 x = q • x) ∧
      ∀ x, s ≤ ‖x‖ → ‖x‖ ≤ L → p 1 x = ρ • x := by
  let φ : ContDiffBump (0 : ℝ × E) := ⟨L,L+1,by linarith,by linarith⟩
  let ψ : ContDiffBump (0 : E) := ⟨r,s,hr,hs⟩
  let d := fun q : ℝ × E => φ q * (1-ψ q.2)
  let u := fun q : ℝ × E => d q • ((0:ℝ), q.1 • (-q.2))
  have hd : ContDiff ℝ ∞ d :=
    φ.contDiff.mul (contDiff_const.sub (ψ.contDiff.comp contDiff_snd))
  have hu : ContDiff ℝ ∞ u :=
    hd.smul (contDiff_const.prodMk (contDiff_fst.smul contDiff_snd.neg))
  have hk : HasCompactSupport u := by
    apply HasCompactSupport.intro (isCompact_closedBall (0 : ℝ × E) φ.rOut)
    intro z hz
    have he := φ.zero_of_le_dist (not_le.mp (mt mem_closedBall.mpr hz)).le
    simp [u,d,he]
  obtain ⟨δ,hδ,hδ',A,hA,hf,hi⟩ := small_step hu hk
  have ht (z : ℝ × E) : (A z).1 = z.1 := by simp [hA,u]
  let p := slice A ht
  have hc (t : ℝ) (x : E) : p t x = (1 - δ * d (t,x) * t) • x := by
    change (A (t,x)).2 = _
    rw [hA]
    change x + δ • (d (t,x) • (t • (-x))) = _
    module
  have hp : SmoothIsotopy (L+1) p := by
    refine ⟨?_, ?_, hf.snd, hi.snd⟩
    · apply Perm.ext
      intro x
      simp [hc]
    · intro t x hx
      have hφ : φ (t,x) = 0 := φ.zero_of_le_dist (by
        rw [dist_zero_right, Prod.norm_def]
        exact hx.le.trans (le_max_right _ _))
      simp [hc,d,hφ]
  refine ⟨p,1-δ,hp,sub_pos.mpr hδ',sub_lt_self _ hδ,?_,?_,?_⟩
  · intro t x hx
    have hψ := ψ.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr hx)
    simp [hc,d,hψ]
  · intro x
    have h0 : 0 ≤ d (1,x) := mul_nonneg φ.nonneg (sub_nonneg.mpr ψ.le_one)
    have h1 : d (1,x) ≤ 1 :=
      mul_le_one₀ φ.le_one (sub_nonneg.mpr ψ.le_one) (sub_le_self _ ψ.nonneg)
    refine ⟨1 - δ*d (1,x),sub_pos.mpr ?_,sub_le_self _ (mul_nonneg hδ.le h0),?_⟩
    · exact (mul_le_of_le_one_right hδ.le h1).trans_lt hδ'
    · rw [hc, mul_one]
  · intro x hx hl
    have hψ : ψ x = 0 := ψ.zero_of_le_dist (by rwa [dist_zero_right])
    have hφ : φ (1,x) = 1 := φ.one_of_mem_closedBall (by
      rw [mem_closedBall,dist_zero_right,Prod.norm_def]
      exact max_le (by simpa using hL) hl)
    simp [hc,d,hφ,hψ]

omit [FiniteDimensional ℝ E] in
private theorem radial_power {g : Perm E}
    (h : ∀ x, ∃ q : ℝ, 0 < q ∧ q ≤ 1 ∧ g x = q • x) (m : ℕ) (x : E) :
    ∃ q : ℝ, 0 < q ∧ q ≤ 1 ∧ (g^m) x = q • x := by
  induction m with
  | zero => exact ⟨1,zero_lt_one,le_rfl,by simp⟩
  | succ m ih =>
    obtain ⟨q,hq,hq',he⟩ := ih
    obtain ⟨a,ha,ha',hf⟩ := h ((g^m) x)
    exact ⟨a*q,mul_pos ha hq,mul_le_one₀ ha' hq.le hq',
      by rw [pow_succ',Perm.mul_apply,hf,he,mul_smul]⟩

omit [FiniteDimensional ℝ E] in
private theorem radial_le {g : Perm E}
    (h : ∀ x, ∃ q : ℝ, 0 < q ∧ q ≤ 1 ∧ g x = q • x) (x : E) :
    ‖g x‖ ≤ ‖x‖ := by
  obtain ⟨q,hq,hq',he⟩ := h x
  rw [he,norm_smul,Real.norm_of_nonneg hq.le]
  exact mul_le_of_le_one_left (norm_nonneg _) hq'

/-- The protected radius can be any positive number strictly smaller than
the target radius. The domain radius is arbitrary. Even the isotopy fixes
the protected ball pointwise. -/
theorem relativeCompression (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {r R : ℝ} (R₀ : ℝ) (hr : 0 < r) (hR : r < R) :
    ∃ p : ℝ → Perm E, SmoothIsotopy (max R₀ 1 + 1) p ∧
      (∀ t x, ‖x‖ ≤ r → p t x = x) ∧
      (∀ x, ∃ q : ℝ, 0 < q ∧ q ≤ 1 ∧ p 1 x = q • x) ∧
      MapsTo (p 1) (closedBall (0:E) R₀) (ball 0 R) := by
  let L := max R₀ 1
  have hL : 1 ≤ L := le_max_right _ _
  have hL' := zero_lt_one.trans_le hL
  obtain ⟨s,hrs,hsR⟩ := exists_between hR
  have hs := hr.trans hrs
  obtain ⟨p,ρ,hp,hρ,hρ',hfix,hrad,hout⟩ := radial_step E hr hrs hL
  have step (x : E) (hx : ‖x‖ ≤ L) : ‖p 1 x‖ ≤ max s (ρ*‖x‖) := by
    rcases le_total ‖x‖ s with he | he
    · exact (radial_le hrad x).trans (he.trans (le_max_left ..))
    rw [hout _ he hx,norm_smul,Real.norm_of_nonneg hρ.le]
    exact le_max_right ..
  obtain ⟨m,hm⟩ := exists_pow_lt_of_lt_one (div_pos hs hL') hρ'
  refine ⟨_,hp.pow m,?_,radial_power hrad m,?_⟩
  · intro t x hx
    clear hm
    induction m with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', Perm.mul_apply]
      rw [ih,hfix _ _ hx]
  · intro x hx
    have hx' : ‖x‖ ≤ L := (mem_closedBall_zero_iff.mp hx).trans (le_max_left _ _)
    have iter (j : ℕ) : ‖(p 1 ^ j) x‖ ≤ max s (ρ^j * ‖x‖) := by
      induction j with
      | zero => rw [pow_zero,pow_zero,Perm.one_apply,one_mul]; exact le_max_right ..
      | succ j ih =>
        rw [pow_succ',Perm.mul_apply,pow_succ',mul_assoc]
        apply (step _ ((radial_le (radial_power hrad j) _).trans hx')).trans
        apply max_le (le_max_left ..)
        apply (mul_le_mul_of_nonneg_left ih hρ.le).trans
        rw [mul_max_of_nonneg _ _ hρ.le]
        exact max_le ((mul_le_of_le_one_left hs.le hρ'.le).trans (le_max_left ..))
          (le_max_right ..)
    apply mem_ball_zero_iff.mpr
    apply lt_of_le_of_lt (iter m) (max_lt hsR _)
    exact ((mul_le_mul_of_nonneg_left hx' (pow_nonneg hρ.le m)).trans_lt
      ((lt_div_iff₀ hL').mp hm)).trans hsR

/-- The prescribed-support version used at the end of the argument. -/
theorem radialCompression (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (R₀ : ℝ) {R : ℝ} (hR : 1 < R) :
    ∃ p : ℝ → Perm E, SmoothIsotopy (max R₀ 1 + 1) p ∧
      (∀ t x, ‖x‖ ≤ 1 → p t x = x) ∧
      (∀ x, ∃ q : ℝ, 0 < q ∧ q ≤ 1 ∧ p 1 x = q • x) ∧
      MapsTo (p 1) (closedBall (0:E) R₀) (ball 0 R) :=
  relativeCompression E R₀ zero_lt_one hR

end Critical.Calculus
