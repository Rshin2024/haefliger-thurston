import PrefixGradedPolynomial
import HopfBCH
/-!
# Closure of the logarithm, the BCH multiplication and their Taylor laws

The vector polynomials factor out one T. A congruence to order N-1
between them is an order N assertion for the actual displacement.
-/
noncomputable section
namespace HaefligerThurston.Prefix.Graded
open Smooth Polynomial Finset Hopf
open scoped Topology ContDiff
variable {P ι : Type} [Fintype ι] [DecidableEq ι] {N a : ℕ} {s : Parameters P ι N}
  {U W : V P ι} {f : Poly P ι}

def delta (n : ℕ) (U : V P ι) := Evaluation.disp (formal P ι) X n U

def combine (n : ℕ) (U W : V P ι) :=
  Evaluation.merge (formal P ι) X (Dynkin.polynomial (n+2)) U W

def inverseLog (n : ℕ) (U : V P ι) := Evaluation.log (formal P ι) X n U (n+1)

def combinedMove (n : ℕ) (U W : V P ι) (i : ι) :=
  delta n W i + Evaluation.taylor (formal P ι) X (n+2) W (delta n U i)

namespace Vector
variable (u : Vector s 1 U)
include u

lemma op (v : Good s a f) (k : ℕ) :
    Good s (k+a) (Evaluation.op (formal P ι) U k f) := by
  induction k with
  | zero => rw [Evaluation.op_zero,zero_add];exact v
  | succ k ih =>
    rw [Evaluation.op_succ,show k+1+a=1+(k+a) by omega]
    exact u.act ih

lemma taylor (v : Good s a f) (k : ℕ) :
    Good s a (Evaluation.taylor (formal P ι) X k U f) :=
  Good.sum fun j _ => Good.weight j ((u.op v j).rat _)

lemma nonlinear (n : ℕ) (i : ι) :
    Good s 2 (Evaluation.nonlinear (formal P ι) X n U i) := by
  apply Good.sum
  intro k _
  apply Good.weight
  apply Good.rat
  rw [Evaluation.op_succ_right,act_coord]
  exact u.op (u i) (k+1)

lemma disp (n : ℕ) : Vector s 1 (delta n U) :=
  fun i => (u.nonlinear n i).shift.sub (u i)

lemma logarithm (n l : ℕ) : Vector s 1 (Evaluation.log (formal P ι) X n U l) := by
  induction l with
  | zero => exact zero s _
  | succ l ih => exact fun i => (ih.nonlinear n i).shift.sub (u i)

lemma tree (w : Vector s 1 W) (t : Term) :
    Vector s 1 (Evaluation.tree (formal P ι) X U W t) := by
  induction t with
  | first => exact u
  | second => exact w
  | bracket a b x y => exact x.shifted y

lemma extra (w : Vector s 1 W) (ts : Terms) :
    Vector s 1 (Evaluation.extra (formal P ι) X U W ts) := by
  induction ts with
  | nil => exact zero s _
  | cons x ts ih =>
    obtain ⟨c,a,b⟩ := x
    exact ((u.tree w (.bracket a b)).rat c).add ih

lemma combined (w : Vector s 1 W) (n : ℕ) : Vector s 1 (combine n U W) :=
  (u.add w).add (u.extra w _)

lemma composed (w : Vector s 1 W) (n : ℕ) : Vector s 1 (combinedMove n U W) :=
  fun i => (w.disp n i).add (w.taylor (u.disp n i) _)

end Vector

lemma expansion_add (U : V P ι) (f g : Poly P ι) (n : ℕ) :
    Evaluation.taylor (formal P ι) X n U (f+X*g) =
      Evaluation.taylor (formal P ι) X n U f + X*Evaluation.taylor (formal P ι) X n U g := by
  have h (k : ℕ) : Evaluation.op (formal P ι) U k (f+X*g) =
      Evaluation.op (formal P ι) U k f + X*Evaluation.op (formal P ι) U k g := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Evaluation.op_succ,ih,Evaluation.op_succ,Evaluation.op_succ]
      rw [show ∀ a b : Poly P ι, act (formal P ι) U (a+b) =
        act (formal P ι) U a + act (formal P ι) U b from fun _ _ => by
          simp only [act,map_add,mul_add,sum_add_distrib],
        Evaluation.act_const (Evaluation.Poly.flat _)]
  unfold Evaluation.taylor
  rw [Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl;intro k _
  rw [h,smul_add,mul_add,←mul_smul_comm]
  ring

theorem combined_cong (n : ℕ) (U W : V P ι) (i : ι) :
    Evaluation.Cong X (n+1) (combinedMove n U W i) (delta n (combine n U W) i) := by
  have h := Evaluation.bch_polynomial (Dynkin.certificate (n+2))
    (Evaluation.Poly.flat (source P ι)) U W ((formal P ι).coord i)
  rw [Evaluation.coordinate,expansion_add,Evaluation.coordinate,Evaluation.coordinate] at h
  change X^(n+2) ∣ ((formal P ι).coord i + X * delta n W i +
    X*Evaluation.taylor (formal P ι) X (n+2) W (delta n U i)) -
    ((formal P ι).coord i + X * delta n (combine n U W) i) at h
  rw [add_assoc,add_sub_add_left_eq_sub,←mul_add,←mul_sub] at h
  rw [Evaluation.Cong,X_pow_dvd_iff]
  intro j hj
  rw [←coeff_X_mul]
  exact (X_pow_dvd_iff.mp h) (j+1) (by omega)

theorem log_cong (n : ℕ) (U : V P ι) :
    Evaluation.Close X (n+1) (delta n (inverseLog n U)) U :=
  Evaluation.disp_log (Evaluation.Poly.flat _) _ _ _

end HaefligerThurston.Prefix.Graded
