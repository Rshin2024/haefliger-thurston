import ThinInternalDerivatives
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Higher derivatives of an inverse on the real line

Differentiate the product of the derivative of the inverse with the
pulled-back derivative of the forward map. The leading term is isolated
before estimating, so all other inverse derivatives are of lower order.
-/

noncomputable section
namespace HaefligerThurston.ThinArray.Internal.Line
open Rapid Real Set
open scoped ContDiff

variable {f g : ℝ → ℝ} {b c d x : ℝ} {n : ℕ}

def mass (n : ℕ) : ℝ := ∑ j ∈ Finset.range (n+1), ((n+1).choose (j+1) : ℝ)

lemma mass_nn (n : ℕ) : 0 ≤ mass n := by unfold mass; positivity

lemma reciprocal (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (e : f * g = fun _ => 1)
    (hc : At f (n+1) x c) (hd : At g n x d) (hb : ‖g x‖ ≤ b) :
    ‖iteratedFDeriv ℝ (n+1) g x‖ ≤ b * (mass n * c * d) := by
  let R (j : ℕ) := ((n+1).choose (j+1) : ℝ) * iteratedDeriv (j+1) f x *
    iteratedDeriv (n+1-(j+1)) g x
  have he := iteratedDeriv_mul (n:=n+1) (x:=x) (hf.of_le (by simp)).contDiffAt
    (hg.of_le (by simp)).contDiffAt
  rw [e,iteratedDeriv_const,ite_eq_right (Nat.succ_ne_zero _),Finset.sum_range_succ',
    Nat.choose_zero_right,Nat.cast_one,one_mul,iteratedDeriv_zero,Nat.sub_zero] at he
  change (0:ℝ) = ∑ j ∈ Finset.range (n+1), R j + _ at he
  have hp : f x * iteratedDeriv (n+1) g x = -(∑ j ∈ Finset.range (n+1), R j) :=
    eq_neg_of_add_eq_zero_right he.symm
  have he' : g x * f x = 1 := (mul_comm _ _).trans (congrFun e x)
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,← one_mul (iteratedDeriv (n+1) g x),
    ← he',mul_assoc,hp,norm_mul,norm_neg]
  apply mul_le_mul hb _ (norm_nonneg _) ((norm_nonneg _).trans hb)
  apply (norm_sum_le _ _).trans
  rw [mass,Finset.sum_mul,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j hj
  have hj' := Finset.mem_range.mp hj
  unfold R
  rw [norm_mul,norm_mul,Real.norm_of_nonneg (Nat.cast_nonneg _),
    ← norm_iteratedFDeriv_eq_norm_iteratedDeriv,← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hc _ (by omega)) (by positivity))
    (hd _ (by omega)) (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hc.nonneg)

lemma smooth_deriv (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (deriv f) :=
  (hf.of_le (show (∞:WithTop ℕ∞)+1 ≤ ∞ by simp)).deriv'

lemma deriv_bound (h : ∀ j ≤ n, ‖iteratedFDeriv ℝ (j+1) f x‖ ≤ c) :
    At (deriv f) n x c := by
  intro j hj
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,← iteratedDeriv_succ',
    ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  exact h j hj

lemma inverse_eq (F : Spatial ℝ) :
    (deriv F.perm ∘ F.perm.symm) * deriv F.perm.symm = fun _ => 1 := by
  funext x
  rw [Pi.mul_apply,Function.comp_apply,← deriv_comp x
    (F.smooth.differentiable (by simp) _) (F.inverse.differentiable (by simp) _)]
  have e : F.perm ∘ F.perm.symm = id := funext F.perm.apply_symm_apply
  rw [e,deriv_id]

end HaefligerThurston.ThinArray.Internal.Line
