import HopfPower

/-!
# The Euler equation for exp x exp y

At each step the correction to the logarithmic derivative increases
the minimum word length. Iteration therefore terminates algebraically.
-/

noncomputable section
namespace HaefligerThurston.Hopf.Dynkin
open IsNilpotent
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type} [Ring A] [Algebra ℚ A]
  {x y z w : A} {n m k : ℕ}


lemma tail_self (z : A) (r m : ℕ) : tail r m z z = 0 := by
  have e (i : ℕ) : iter z z (i+1) = 0 := by
    induction i with
    | zero => rw [iter,iter,lie_self]
    | succ i ih => rw [iter,ih,lie_zero]
  exact Finset.sum_eq_zero (fun i _ => by rw [e,smul_zero])

lemma exp_sub (hz : z ∈ depth x y 1) (h : z^n = 0) : exp z - 1 ∈ depth x y 1 := by
  rw [exp_eq_sum (pow_eq_zero_of_le (Nat.le_succ _) h),Finset.sum_range_succ',
    Nat.factorial_zero,Nat.cast_one,inv_one,pow_zero,one_smul,add_sub_cancel_right]
  apply Submodule.sum_mem
  intro i _
  exact Submodule.smul_mem _ _ (depth_anti (by omega : 1 ≤ i+1) (depth_pow hz _))

namespace Euler
variable (E : Euler x y n)

lemma exp_pure (hz : z ∈ depth x y 1) (he : E.D z = z) : E.D (exp z) = z * exp z := by
  rw [E.deriv.exp_derivative (E.nil hz) (show 2*n ≤ 2*n+2 by omega), he, tail_self,add_zero]

lemma exp_product (hm : 2*n ≤ m+2) :
    E.D (exp x * exp y) = (x+y+tail 1 m x y) * (exp x * exp y) := by
  have hx := E.nil (left_mem x y)
  have hc := conjugate_tail hx y hm
  have e : (y+tail 1 m x y) * exp x = exp x * y := by
    rw [← hc,mul_assoc,exp_neg_mul_exp_self (show IsNilpotent x from ⟨n,hx⟩),mul_one]
  rw [E.deriv _ _,E.exp_pure (left_mem x y) E.first,E.exp_pure (right_mem x y) E.second,
    add_assoc, add_mul, ← mul_assoc (y + _), e, mul_assoc, mul_assoc]

lemma unique (hz : z ∈ depth x y 1) (hu : w ∈ depth x y 1) (he : E.D w = z*w) :
    w = 0 := by
  have h (i : ℕ) : w ∈ depth x y (i+1) := by
    induction i with
    | zero => exact hu
    | succ i ih =>
      apply E.reflects hu (by omega)
      rw [he]
      exact depth_anti (by omega : i+1+1 ≤ 1+(i+1)) (depth_mul hz ih)
  exact E.ends (depth_anti (Nat.le_succ n) (h n))

lemma solve (hm : 2*n ≤ m+2) (hz : z ∈ depth x y 1)
    (h : E.D z + tail 2 m z (E.D z) = x+y+tail 1 m x y) :
    exp z = exp x * exp y := by
  have hx := left_mem x y
  have hy := right_mem x y
  apply sub_eq_zero.mp
  refine E.unique (Submodule.add_mem _ (Submodule.add_mem _ hx hy) (depth_tail hx hy 1 m)) ?_ ?_
  · have a := exp_sub hx (E.nil hx)
    have b := exp_sub hy (E.nil hy)
    have c := exp_sub hz (E.nil hz)
    have d := depth_anti (by decide : 1 ≤ 1+1) (depth_mul a b)
    have e : exp z - exp x * exp y =
        (exp z-1) - ((exp x-1)*(exp y-1) + (exp x-1) + (exp y-1)) := by
      rw [sub_mul,mul_sub,one_mul,mul_one]
      abel
    rw [e]
    exact Submodule.sub_mem _ c (Submodule.add_mem _ (Submodule.add_mem _ d a) b)
  · rw [map_sub,E.exp_product hm,E.deriv.exp_derivative (E.nil hz) hm,h,mul_sub]

theorem iterate_solve (hm : 2*n ≤ m+2) (z : ℕ → A) (hz : ∀ i, z i ∈ depth x y 1)
    (step : ∀ i, E.D (z (i+1)) = x+y+tail 1 m x y - tail 2 m (z i) (E.D (z i))) :
    exp (z (n+1)) = exp x * exp y := by
  have h (i : ℕ) : z (i+1) - z i ∈ depth x y (i+1) := by
    induction i with
    | zero => exact Submodule.sub_mem _ (hz _) (hz _)
    | succ i ih =>
      have d := E.preserves ih
      rw [map_sub] at d
      have e := depth_tail_diff (hz (i+1)) (hz i) (E.preserves (hz _)) ih d 2 m
      apply E.reflects (Submodule.sub_mem _ (hz _) (hz _)) (by omega)
      rw [map_sub, congrArg₂ (·-·) (step (i+1)) (step i), sub_sub_sub_cancel_left,← neg_sub]
      exact Submodule.neg_mem _ e
  have e := sub_eq_zero.mp (E.ends (depth_anti (Nat.le_succ n) (h n)))
  apply E.solve hm (hz _)
  have he := step n
  rw [← e] at he
  exact eq_sub_iff_add_eq.mp he

end Euler
end HaefligerThurston.Hopf.Dynkin
