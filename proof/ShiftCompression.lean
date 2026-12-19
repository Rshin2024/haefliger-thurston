import ShiftIsotopy
import FactorLocal
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Tactic.Module

/-!
# Compactly supported compression in a finite-dimensional normed space

An arbitrarily large closed ball can be put into an arbitrarily small
nonempty open set by a smooth diffeomorphism isotopic to the identity.
On a larger ball the endpoint is a homothety about a prescribed center.
A single small perturbation on time × space supplies all time slices
and their jointly smooth inverses. We iterate a fixed positive number
of times to obtain the desired contraction.
-/

noncomputable section
namespace HaefligerThurston.Shifts
open Filter Topology Set Metric
open HaefligerThurston.Rapid
open scoped ContDiff NNReal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace Isotopy

lemma one (s : ℝ) : Isotopy (1 : Diff E) (fun _ => 1) s where
  start _ _ := rfl
  finish _ _ := rfl
  inside _ _ _ := rfl
  forward := by simpa only [one_smul] using
    (show ContDiff ℝ ∞ (Prod.snd : ℝ × E → E) from contDiff_snd)
  inverse := by simpa only [inv_one,one_smul] using
    (show ContDiff ℝ ∞ (Prod.snd : ℝ × E → E) from contDiff_snd)

lemma mul {g h : Diff E} {p q : ℝ → Diff E} {s r : ℝ}
    (a : Isotopy g p s) (b : Isotopy h q r) :
    Isotopy (g*h) (fun t => p t * q t) (max s r) where
  start t ht := by rw [a.start t ht,b.start t ht,one_mul]
  finish t ht := by rw [a.finish t ht,b.finish t ht]
  inside t := (a.inside t).mul (b.inside t)
  forward := by
    simp only [mul_smul]
    exact a.forward.comp (contDiff_fst.prodMk b.forward)
  inverse := by
    simp only [mul_inv_rev,mul_smul]
    exact b.inverse.comp (contDiff_fst.prodMk a.inverse)

lemma pow {g : Diff E} {p : ℝ → Diff E} {s : ℝ} (a : Isotopy g p s) (n : ℕ) :
    Isotopy (g^n) (fun t => p t ^ n) s := by
  induction n with
  | zero => simpa only [pow_zero] using (one (E:=E) s)
  | succ n ih => simpa only [pow_succ,max_self] using ih.mul a

end Isotopy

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
  exact ⟨δ,hd,hd',Factor.perturbation (u := δ • u) (contDiff_const.smul hu) hK hb⟩

section Slices

variable (A : (ℝ × E) ≃ₜ (ℝ × E)) (hA : ContDiff ℝ ∞ (⇑A))
    (hi : ContDiff ℝ ∞ (⇑A.symm)) (ht : ∀ q, (A q).1 = q.1) {s : ℝ}
    (hs : ∀ t x, s < ‖x‖ → (A (t,x)).2 = x)

private def fiber (t : ℝ) : Equiv.Perm E where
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

private def slice (t : ℝ) : Diff E :=
  ⟨fiber A ht t, (hA.comp (contDiff_const.prodMk contDiff_id)).snd,
    (hi.comp (contDiff_const.prodMk contDiff_id)).snd,s,hs t⟩

private lemma slice_isotopy (h₀ : ∀ x, (A (0,x)).2 = x) :
    Isotopy (slice A hA hi ht hs 1) (fun t => slice A hA hi ht hs (Real.smoothTransition t)) s := by
  constructor
  · intro t h
    rw [Real.smoothTransition.zero_of_nonpos h]
    exact FaithfulSMul.eq_of_smul_eq_smul (α := E) h₀
  · intro t h
    rw [Real.smoothTransition.one_of_one_le h]
  · intro t
    exact hs (Real.smoothTransition t)
  · exact (hA.comp ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd)).snd
  · exact (hi.comp ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd)).snd

end Slices


set_option maxHeartbeats 900000 in
/-- One small homothety with support in the ball of radius R+1. -/
theorem homothety_step [FiniteDimensional ℝ E] (c : E) {R : ℝ} (hR : 1 ≤ R) :
    ∃ (ρ : ℝ) (g : Diff E) (p : ℝ → Diff E),
      0 < ρ ∧ ρ < 1 ∧ Isotopy g p (R+1) ∧
      ∀ x : E, ‖x‖ ≤ R → g • x = c + ρ • (x-c) := by
  let φ : ContDiffBump (0 : ℝ × E) := ⟨R,R+1,by linarith,by linarith⟩
  let u : ℝ × E → ℝ × E := fun q => φ q • ((0:ℝ), q.1 • (c-q.2))
  have hu : ContDiff ℝ ∞ u := φ.contDiff.smul
    (contDiff_const.prodMk (contDiff_fst.smul (contDiff_const.sub contDiff_snd)))
  have hk : HasCompactSupport u := HasCompactSupport.smul_right
    (f' := fun q : ℝ × E => ((0:ℝ), q.1 • (c-q.2))) φ.hasCompactSupport
  obtain ⟨δ,hd,hd',A,hA,hf,hi⟩ := small_step hu hk
  have ht (q : ℝ × E) : (A q).1 = q.1 := by simp [hA,u]
  have hs (t : ℝ) (x : E) (hx : R+1 < ‖x‖) : (A (t,x)).2 = x := by
    have hzero : φ (t,x) = 0 := φ.zero_of_le_dist (by
      rw [dist_zero_right,Prod.norm_def]
      exact hx.le.trans (le_max_right _ _))
    simp [hA,u,hzero]
  have h₀ (x : E) : (A (0,x)).2 = x := by simp [hA,u]
  refine ⟨1-δ,_,_,by linarith,by linarith,slice_isotopy A hf hi ht hs h₀,?_⟩
  intro x hx
  have hone : φ (1,x) = 1 := φ.one_of_mem_closedBall (by
    rw [mem_closedBall,dist_zero_right,Prod.norm_def]
    exact max_le (by simpa using hR) hx)
  change (A (1,x)).2 = _
  rw [hA]
  change x + δ • (φ (1,x) • ((1:ℝ) • (c-x))) = _
  rw [hone,one_smul,one_smul]
  module

/-- A fixed compactly supported contraction is affine on an entire
neighborhood of the source and remains there under iteration. -/
lemma homothety_pow {g : Diff E} {c : E} {r ρ : ℝ} (h₀ : 0 < ρ) (h₁ : ρ < 1)
    (hg : ∀ x : E, ‖x‖ ≤ |r| + 2*‖c‖ + 2 → g • x = c + ρ • (x-c))
    (n : ℕ) {x : E} (hx : x ∈ closedBall (0:E) (r+1)) :
    g^n • x = c + ρ^n • (x-c) := by
  rw [mem_closedBall,dist_zero_right] at hx
  induction n with
  | zero => simp
  | succ n ih =>
    have hnorm : ‖c + ρ^n • (x-c)‖ ≤ |r| + 2*‖c‖ + 2 := by
      apply (norm_add_le _ _).trans
      rw [norm_smul,Real.norm_of_nonneg (pow_nonneg h₀.le _)]
      have hle : ρ^n * ‖x-c‖ ≤ ‖x-c‖ :=
        mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ h₀.le h₁.le)
      linarith [norm_sub_le x c,le_abs_self r]
    rw [pow_succ',mul_smul,ih,hg _ hnorm,pow_succ',mul_smul]
    congr 2
    abel


section Compression

variable [FiniteDimensional ℝ E]

/-- The center is prescribed, and all points of the enlarged closed ball
follow one common affine formula at the endpoint. -/
theorem compress_affine (r : ℝ) (c : E) {V : Set E} (hV : V ∈ 𝓝 c) :
    ∃ (J : Diff E) (p : ℝ → Diff E) (θ : ℝ),
      Isotopy J p (|r| + 2*‖c‖ + 2 + 1) ∧ 0 < θ ∧ θ < 1 ∧
      MapsTo (act J) (closedBall (0:E) (r+1)) V ∧
      ∀ x ∈ closedBall (0:E) (r+1), J • x = c + θ • (x-c) := by
  obtain ⟨d,hd,hsub⟩ := Metric.mem_nhds_iff.mp hV
  obtain ⟨ρ,g,p,h₀,h₁,hi,hg⟩ := homothety_step c
    (R := |r| + 2*‖c‖ + 2) (by linarith [norm_nonneg c,abs_nonneg r])
  let B := |r| + ‖c‖ + 1
  have hb : 0 < B := by unfold B; positivity
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (div_pos hd hb) h₁
  have hn' : ρ^(n+1) < d / B :=
    (pow_le_pow_of_le_one h₀.le h₁.le (Nat.le_succ n)).trans_lt hn
  have hpow : 0 < ρ^(n+1) := pow_pos h₀ _
  have hk : ρ^(n+1) < 1 := (pow_le_pow_of_le_one h₀.le h₁.le
    (by omega : 1 ≤ n+1)).trans_lt (by simpa using h₁)
  have ha (x : E) (hx : x ∈ closedBall (0:E) (r+1)) :=
    homothety_pow (r:=r) h₀ h₁ hg (n+1) hx
  refine ⟨_,_,_,hi.pow (n+1),hpow,hk,?_,ha⟩
  intro x hx
  apply hsub
  rw [mem_ball,dist_eq_norm,act,ha x hx,add_sub_cancel_left,norm_smul,
    Real.norm_of_nonneg hpow.le]
  apply lt_of_le_of_lt _ ((lt_div_iff₀ hb).mp hn')
  apply mul_le_mul_of_nonneg_left _ hpow.le
  rw [mem_closedBall,dist_zero_right] at hx
  unfold B
  linarith [norm_sub_le x c,le_abs_self r]

/-- Compactly supported compression of any closed ball into any nonempty
open target, in particular the active planar rectangle. -/
theorem compress (r : ℝ) {V : Set E} (ho : IsOpen V) (hv : V.Nonempty) :
    ∃ J : Diff E, MapsTo (act J) (closedBall (0:E) r) V := by
  obtain ⟨c,hc⟩ := hv
  obtain ⟨J,_,_,_,_,_,hj,_⟩ := compress_affine r c (ho.mem_nhds hc)
  exact ⟨J,hj.mono_left (closedBall_subset_closedBall (by linarith))⟩

theorem compress_bounded {D V : Set E} (hD : Bornology.IsBounded D)
    (ho : IsOpen V) (hv : V.Nonempty) : ∃ J : Diff E, MapsTo (act J) D V := by
  obtain ⟨r,hr⟩ := hD.subset_closedBall (0:E)
  obtain ⟨J,hJ⟩ := compress r ho hv
  exact ⟨J,hJ.mono_left hr⟩

end Compression

lemma rect_nonempty : rect.Nonempty :=
  (nonempty_Ioo.mpr a_lt_b).prod (nonempty_Ioo.mpr a_lt_b)

theorem compress_rect (r : ℝ) :
    ∃ J : Diff Plane, MapsTo (act J) (closedBall (0:Plane) r) rect :=
  compress r rect_open rect_nonempty

end HaefligerThurston.Shifts
