import FactorGeometry
import FactorLocal
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Tactic.Module

/-!
# Smooth localization and transport of a fragment

The affine expansion is extended by a compactly supported smooth
diffeomorphism. Conjugating the actual fragment agrees everywhere
with the globally affine calculation, including off the patch.
-/

noncomputable section
namespace HaefligerThurston.Factor.Geometry
open Set Metric
open scoped RealInnerProductSpace ContDiff NNReal

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- The fixed compactly supported displacement is multiplied by δ. -/
theorem extension [FiniteDimensional ℝ X] [Nontrivial X] (p : X) :
    ∃ (u : X → X) (d : ℝ), ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧ 0 < d ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ d → ∃ A : X ≃ₜ X,
        ContDiff ℝ ∞ (⇑A) ∧ ContDiff ℝ ∞ (⇑A.symm) ∧
        (∀ x, A x = x + δ • u x) ∧
        (∀ x, ‖x‖ ≤ 2 → A x = expand δ p x) ∧
        ∀ x, 3 ≤ ‖x‖ → A x = x := by
  let φ : ContDiffBump (0:X) := ⟨2,3,by norm_num,by norm_num⟩
  let u := fun x : X => φ x • (x - (4:ℝ) • p)
  have hc : ContDiff ℝ ∞ u :=
    φ.contDiff.smul (contDiff_id.sub contDiff_const)
  have hk : HasCompactSupport u := HasCompactSupport.smul_right
    (f' := fun x => x - (4:ℝ) • p) φ.hasCompactSupport
  obtain ⟨M,hM⟩ := (hk.fderiv ℝ).exists_bound_of_continuous
    (hc.continuous_fderiv (by simp))
  have h0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  refine ⟨u,1/(M+1),hc,hk,by positivity,?_⟩
  intro δ hd hd'
  let K : ℝ≥0 := ⟨δ*M, by positivity⟩
  have hl : K < 1 := by
    rw [← NNReal.coe_lt_coe,NNReal.coe_one]
    change δ*M < 1
    linarith [(le_div_iff₀ (by positivity : 0 < M+1)).mp hd']
  have hbound : ∀ x, ‖fderiv ℝ (δ • u) x‖₊ ≤ K := by
    intro x
    rw [← NNReal.coe_le_coe,coe_nnnorm,fderiv_const_smul (hc.differentiable (by simp) x),
      norm_smul, Real.norm_of_nonneg hd.le]
    exact mul_le_mul_of_nonneg_left (hM x) hd.le
  obtain ⟨A,hA,hf,hi⟩ := perturbation (u := δ • u) (contDiff_const.smul hc) hl hbound
  refine ⟨A,hf,hi,hA,?_,?_⟩
  · intro x hx
    have he := φ.one_of_mem_closedBall (show x ∈ closedBall (0:X) 2 by
      rwa [mem_closedBall,dist_zero_right])
    simp only [hA,Pi.smul_apply,u,he,one_smul,expand]
    module
  · intro x hx
    have he := φ.zero_of_le_dist (show (3:ℝ) ≤ dist x 0 by rwa [dist_zero_right])
    simp only [hA,Pi.smul_apply,u,he,zero_smul,smul_zero,add_zero]

def affine {δ : ℝ} (hd : 0 ≤ δ) (p : X) : X ≃ₜ X where
  toFun := expand δ p
  invFun x := (1+δ)⁻¹ • (x+(4*δ) • p)
  left_inv x := by dsimp only; rw [expand,sub_add_cancel,inv_smul_smul₀ (by positivity : 1+δ ≠ 0)]
  right_inv x := by rw [expand,smul_inv_smul₀ (by positivity : 1+δ ≠ 0), add_sub_cancel_right]
  continuous_toFun := by unfold expand; fun_prop
  continuous_invFun := by fun_prop

def conjugated (A P Q : X ≃ₜ X) (x : X) := A (P (Q.symm (A.symm x)))

omit [InnerProductSpace ℝ X] in
lemma replace {A a P Q : X ≃ₜ X}
    (ha : ∀ z, P z ≠ Q z → A (P z) = a (P z) ∧ A (Q z) = a (Q z)) :
    conjugated A P Q = conjugated a P Q := by
  funext x
  let z := Q.symm (A.symm x)
  let y := Q.symm (a.symm x)
  have hx : A (Q z) = x := by simp [z]
  have hy : a (Q y) = x := by simp [y]
  change A (P z) = a (P y)
  by_cases h : P z = Q z
  · by_cases h' : P y = Q y
    · rw [h,h',hx,hy]
    · have he : y = z := Q.injective (A.injective ((ha y h').2.trans (hy.trans hx.symm)))
      exact (h' (he.symm ▸ h)).elim
  · have he : z = y := Q.injective (a.injective ((ha z h).2.symm.trans (hx.trans hy.symm)))
    rw [(ha z h).1,he]

/-- The two cumulative cutoffs ψ and ψ+ρ each have absolute value at
most one. The single displacement g has a uniform small C⁰ bound. -/
theorem local_transport {δ : ℝ} (hd : 0 ≤ δ) (hd' : δ ≤ 1/64)
    {p : X} {g : X → X} {ψ ρ : X → ℝ} {A P Q : X ≃ₜ X}
    (hA : ∀ x, ‖x‖ ≤ 2 → A x = expand δ p x)
    (hP : ∀ x, P x = x + (ψ x + ρ x) • g x)
    (hQ : ∀ x, Q x = x + ψ x • g x)
    (hψ : ∀ x, |ψ x| ≤ 1) (hψρ : ∀ x, |ψ x+ρ x| ≤ 1)
    (hρ : tsupport ρ ⊆ patch p)
    (hg : ∀ x, ‖g x‖ ≤ δ/8) (hs : ∀ x, 1+δ/8 < ‖x‖ → g x = 0) :
    (∀ x, 1-δ < ‖x‖ → conjugated A P Q x = x) ∧
    ∀ x, let z := Q.symm ((affine hd p).symm x)
         conjugated A P Q x = x + (1+δ) • (ρ z • g z) := by
  have hsmall (x : X) (c : ℝ) (hc : |c| ≤ 1) : ‖c • g x‖ ≤ δ/8 := by
    rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans (hg x)
  have hkey (z : X) (hz : P z ≠ Q z) : z ∈ patch p ∧ ‖z‖ ≤ 1+δ/8 := by
    have hr : ρ z ≠ 0 := by
      intro h
      exact hz (by rw [hP,hQ,h,add_zero])
    refine ⟨hρ (subset_tsupport ρ hr), ?_⟩
    by_contra! h
    exact hz (by rw [hP,hQ,hs z h,smul_zero,smul_zero])
  have he (z : X) (hz : P z ≠ Q z) : A (P z) = affine hd p (P z) ∧
      A (Q z) = affine hd p (Q z) := by
    have hb := (hkey z hz).2
    constructor
    · apply hA
      rw [hP]
      exact (norm_add_le ..).trans (by linarith [hsmall z _ (hψρ z)])
    · apply hA
      rw [hQ]
      exact (norm_add_le ..).trans (by linarith [hsmall z _ (hψ z)])
  constructor
  · intro x hx
    let z := Q.symm (A.symm x)
    have heq : A (Q z) = x := by simp [z]
    change A (P z) = x
    by_cases hz : P z = Q z
    · rw [hz,heq]
    obtain ⟨hi,hb⟩ := hkey z hz
    have hm := margin hd hd' hi hb (hsmall z _ (hψ z))
    rw [← hQ z] at hm
    rw [← heq, (he z hz).2] at hx
    exact (not_lt.mpr hm hx).elim
  · intro x
    let z := Q.symm ((affine hd p).symm x)
    have heq : affine hd p (Q z) = x := by simp [z]
    rw [replace he]
    change expand δ p (P z) = x + (1+δ) • (ρ z • g z)
    change expand δ p (Q z) = x at heq
    rw [← heq,hP,hQ,expand,expand]
    module

end HaefligerThurston.Factor.Geometry
