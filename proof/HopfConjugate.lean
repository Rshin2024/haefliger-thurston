import Mathlib.RingTheory.Nilpotent.Exp
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Tactic.Abel

/-!
# A finite logarithmic derivative identity

Conjugation by exp z acts by the exponential of ad z. Applying the
same calculation to the commutator of left multiplication by z with
a derivation gives the logarithmic derivative as a finite Lie series.
-/

noncomputable section
namespace HaefligerThurston.Hopf.Dynkin
open IsNilpotent
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type} [Ring A] [Algebra ℚ A]
  {x y z w : A} {n m k : ℕ}


def iter (x y : A) : ℕ → A
  | 0 => y
  | k+1 => ⁅x,iter x y k⁆

def cf (i : ℕ) : ℚ := (i.factorial : ℚ)⁻¹

def tail (r m : ℕ) (x y : A) : A :=
  ∑ i ∈ Finset.range m, cf (i+r) • iter x y (i+1)

abbrev L (z : A) : Module.End ℚ A := LinearMap.mulLeft ℚ z
abbrev R (z : A) : Module.End ℚ A := LinearMap.mulRight ℚ z

lemma left_power (h : z^n = 0) : (L z)^n = 0 := by
  rw [L,LinearMap.pow_mulLeft,h,LinearMap.mulLeft_zero_eq_zero]

lemma right_power (h : z^n = 0) : (R z)^n = 0 := by
  rw [R,LinearMap.pow_mulRight,h,LinearMap.mulRight_zero_eq_zero]

lemma left_exp (h : z^n = 0) (x : A) : exp (L z) x = exp z * x := by
  rw [exp_eq_sum (left_power h),exp_eq_sum h,LinearMap.sum_apply,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [LinearMap.smul_apply,L,LinearMap.pow_mulLeft,LinearMap.mulLeft_apply,smul_mul_assoc]

lemma right_exp (h : z^n = 0) (x : A) : exp (R z) x = x * exp z := by
  rw [exp_eq_sum (right_power h),exp_eq_sum h,LinearMap.sum_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [LinearMap.smul_apply,R,LinearMap.pow_mulRight,LinearMap.mulRight_apply,mul_smul_comm]

lemma iter_ad (x y : A) (i : ℕ) : ((L x + R (-x))^i) y = iter x y i := by
  induction i with
  | zero => rw [pow_zero]; rfl
  | succ i ih =>
    rw [pow_succ', Module.End.mul_apply, ih, LinearMap.add_apply, iter, Ring.lie_def]
    change x * iter x y i + iter x y i * (-x) = _
    rw [mul_neg,sub_eq_add_neg]

theorem conjugate (hz : z^n = 0) (x : A) (h : 2*n ≤ k+1) :
    exp z * x * exp (-z) = ∑ i ∈ Finset.range k, cf i • iter z x i := by
  have hc : Commute (L z) (R (-z)) := LinearMap.commute_mulLeft_right _ _
  have hl := left_power hz
  have hn : (-z)^n = 0 := by rw [neg_pow,hz,mul_zero]
  have hr := right_power hn
  have hk : (L z + R (-z))^k = 0 :=
    hc.add_pow_eq_zero_of_add_le_succ_of_pow_eq_zero hl hr (by omega)
  have e := congrArg (fun F : Module.End ℚ A => F x)
    ((exp_add_of_commute hc ⟨n,hl⟩ ⟨n,hr⟩).symm.trans (exp_eq_sum hk))
  change (exp (L z) * exp (R (-z))) x = _ at e
  rw [Module.End.mul_apply, left_exp hz, right_exp hn, ← mul_assoc,
    LinearMap.sum_apply] at e
  simpa only [LinearMap.smul_apply,iter_ad,cf] using e

lemma conjugate_tail (hz : z^n = 0) (x : A) (h : 2*n ≤ m+2) :
    exp z * x * exp (-z) = x + tail 1 m z x := by
  rw [conjugate hz x (k:=m+1) (by omega),Finset.sum_range_succ',add_comm]
  simp [cf,iter,tail]

def Leibniz (D : Module.End ℚ A) : Prop := ∀ x y, D (x*y) = D x * y + x * D y

variable {D : Module.End ℚ A}

lemma Leibniz.one (hd : Leibniz D) : D 1 = 0 := by
  have h := hd 1 1
  rw [one_mul, one_mul, mul_one] at h
  exact add_left_cancel (show D 1 + D 1 = D 1 + 0 by rw [← h,add_zero])

lemma Leibniz.iter_apply (hd : Leibniz D) (z x : A) (k : ℕ) :
    iter (L z) D (k+1) x = -(iter z (D z) k * x) := by
  induction k generalizing x with
  | zero =>
    rw [iter,iter,iter,Ring.lie_def,LinearMap.sub_apply,Module.End.mul_apply,Module.End.mul_apply]
    change z * D x - D (z*x) = _
    rw [hd z x]
    abel
  | succ k ih =>
    rw [iter,Ring.lie_def,LinearMap.sub_apply,Module.End.mul_apply,Module.End.mul_apply,
      ih,ih,iter,Ring.lie_def]
    change z * -(iter z (D z) k * x) - -(iter z (D z) k * (z*x)) = _
    rw [mul_neg,sub_mul,mul_assoc,mul_assoc]
    abel

theorem Leibniz.exp_derivative (hd : Leibniz D) (hz : z^n = 0) (h : 2*n ≤ m+2) :
    D (exp z) = (D z + tail 2 m z (D z)) * exp z := by
  have e := congrArg (fun F : Module.End ℚ A => F (exp z))
    (conjugate (left_power hz) D (k:=m+2) (by omega))
  have hn : (-z)^n = 0 := by rw [neg_pow,hz,mul_zero]
  have negL : -(L z) = L (-z) := by ext; simp [L]
  change (exp (L z) * D * exp (-(L z))) (exp z) = _ at e
  rw [Module.End.mul_apply,Module.End.mul_apply,negL,left_exp hn,
    exp_neg_mul_exp_self (show IsNilpotent z from ⟨_,hz⟩), hd.one,map_zero,
    LinearMap.sum_apply, Finset.sum_range_succ'] at e
  simp only [LinearMap.smul_apply, hd.iter_apply,smul_neg,Finset.sum_neg_distrib] at e
  have e0 : cf 0 • iter (L z) D 0 (exp z) = D (exp z) := by simp [cf,iter]
  rw [e0,eq_neg_add_iff_add_eq,add_zero,Finset.sum_range_succ'] at e
  rw [tail,add_mul,Finset.sum_mul]
  simp only [smul_mul_assoc]
  rw [add_comm] at e
  simpa only [show cf 1 = 1 by simp [cf],iter,one_smul] using e.symm

end HaefligerThurston.Hopf.Dynkin
