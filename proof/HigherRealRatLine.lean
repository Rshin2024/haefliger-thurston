import HigherRealRatAction
import Mathlib.NumberTheory.BernoulliPolynomials
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# A rational central line

Both the derivative and the unit forward difference are surjective on
polynomials. We use ordinary powers and Bernoulli polynomials for
their respective primitives, with no convergence conditions.
-/

noncomputable section
namespace HaefligerThurston.RationalCE

def shiftSolve (D : (ℚ → ℚ) →ₗ[ℚ] ℚ) : Prop :=
  ∀ f : ℚ → ℚ, Poly f → ∃ u : ℚ → ℚ, Poly u ∧ ∀ z, D (fun t => u (t+z)) = f z

def difference : (ℚ → ℚ) →ₗ[ℚ] ℚ :=
  { toFun := fun f => f 1 - f 0
    map_add' := by intros; simp only [Pi.add_apply];abel
    map_smul' := by intros; simp [mul_sub] }

lemma difference_apply (f : ℚ → ℚ) : difference f = f 1 - f 0 := rfl

open Polynomial

lemma derivative_at (p : ℚ[X]) (z : ℚ) :
    coeff 1 (fun t => evalLine p (t+z)) = evalLine (derivative p) z := by
  have he : (fun t => evalLine p (t+z)) = evalLine (taylor z p) :=
    funext fun t => (taylor_eval z p t).symm
  rw [he,coeff_eval,taylor_coeff_one];rfl

lemma solve_monomials {D : (ℚ → ℚ) →ₗ[ℚ] ℚ}
    (h : ∀ n : ℕ, ∃ p : ℚ[X], ∀ z, D (fun t => evalLine p (t+z)) = z^n) :
    shiftSolve D := by
  intro f hf
  rw [← hf.read]
  generalize readLine f = p
  induction p using Polynomial.induction_on' with
  | add p q i j =>
    obtain ⟨u,hu,eu⟩ := i
    obtain ⟨v,hv,ev⟩ := j
    refine ⟨_,hu.add hv,fun z => ?_⟩
    exact (map_add D (fun t => u (t+z)) (fun t => v (t+z))).trans
      (by rw [eu,ev,map_add];rfl)
  | monomial n a =>
    obtain ⟨p,hp⟩ := h n
    refine ⟨_,(Poly.const a).mul (Poly.eval p),fun z => ?_⟩
    have e := map_smul D a (fun t => evalLine p (t+z))
    rw [hp, smul_eq_mul] at e
    exact e.trans (eval_monomial.symm)

theorem derivative_solve : shiftSolve (coeff 1) := by
  apply solve_monomials
  intro n
  refine ⟨C ((n:ℚ)+1)⁻¹ * X^(n+1),fun z => ?_⟩
  rw [derivative_at]
  change eval z _ = _
  simp only [derivative_C_mul,derivative_X_pow,Nat.add_sub_cancel,eval_mul,
    eval_C,eval_pow,eval_X,Nat.cast_add,Nat.cast_one]
  field_simp

theorem difference_solve : shiftSolve difference := by
  apply solve_monomials
  intro n
  refine ⟨C ((n:ℚ)+1)⁻¹ * Polynomial.bernoulli (n+1),fun z => ?_⟩
  rw [difference_apply,zero_add]
  simp only [evalLine,LinearMap.coe_mk,AddHom.coe_mk,eval_mul,eval_C,
    bernoulli_eval_one_add,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
  field_simp
  ring

theorem derivative_constant {f : ℚ → ℚ} (h : Poly f)
    (hd : ∀ z, coeff 1 (fun t => f (t+z)) = 0) (u : ℚ) : f u = f 0 := by
  rw [← h.read] at hd ⊢
  generalize readLine f = p at hd ⊢
  have hz : derivative p = 0 := eval_inj (by
    rw [map_zero];exact funext fun z => (derivative_at p z).symm.trans (hd z))
  rw [eq_C_of_derivative_eq_zero hz]
  exact eval_C.trans eval_C.symm

theorem difference_constant {f : ℚ → ℚ} (h : Poly f) {a : ℚ} (ha : a ≠ 0)
    (hd : ∀ z, f (a+z) = f z) (u : ℚ) : f u = f 0 := by
  have he (n : ℕ) : f ((n:ℚ)*a) = f 0 := by
    induction n with
    | zero => simp
    | succ n i => rw [Nat.cast_succ,add_mul,one_mul,add_comm,hd,i]
  have hi : Function.Injective (fun n : ℕ => (n:ℚ)*a) :=
    fun _ _ h => Nat.cast_injective (R:=ℚ) (mul_right_cancel₀ ha h)
  have hp : readLine f = C (f 0) := by
    apply eq_of_infinite_eval_eq
    apply (Set.infinite_range_of_injective hi).mono
    rintro _ ⟨n,rfl⟩
    change evalLine (readLine f) _ = _
    rw [h.read, he,eval_C]
  calc
    f u = evalLine (readLine f) u := congrFun h.read.symm u
    _ = f 0 := by rw [hp];exact eval_C

end HaefligerThurston.RationalCE
