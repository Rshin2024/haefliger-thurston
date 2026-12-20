import EvaluationAction
import Mathlib.RingTheory.Nilpotent.Exp
/-!
# Nilpotent operator representation in a differential algebra

On the rational quotient by zⁿ, X acts by X on functions. In particular
zX is a nilpotent operator. The truncated polynomial with the sign from
the manuscript is exactly the inverse of its nilpotent exponential.
-/
noncomputable section
namespace HaefligerThurston.Evaluation
open IsNilpotent
variable {ι A : Type} [Fintype ι] [DecidableEq ι] [CommRing A] [Algebra ℚ A]
  {C : Chart ι A} {z : A}

def divisible (z : A) (n : ℕ) : Submodule ℚ A where
  carrier := {x | z^n ∣ x}
  zero_mem' := dvd_zero _
  add_mem' := fun hx hy => dvd_add hx hy
  smul_mem' q x hx := by
    rw [Algebra.smul_def]
    exact dvd_mul_of_dvd_right hx _

abbrev Mod (z : A) (n : ℕ) := A ⧸ divisible z n
abbrev proj (z : A) (n : ℕ) := (divisible z n).mkQ
abbrev End (z : A) (n : ℕ) := Module.End ℚ (Mod z n)

omit [Fintype ι] [DecidableEq ι] in
lemma proj_eq {x y : A} {n : ℕ} : proj z n x = proj z n y ↔ Cong z n x y := by
  rw [←sub_eq_zero, ←map_sub]
  exact Submodule.Quotient.mk_eq_zero _

lemma act_const {w : A} (hw : Flat C w) (X : ι → A) (f : A) :
    act C X (w*f) = w * act C X f := by
  rw [act_mul]
  simp [act,hw _]

def action (C : Chart ι A) (X : ι → A) : A →ₗ[ℚ] A :=
  AddMonoidHom.toRatLinearMap {
    toFun := act C X
    map_zero' := by simp [act]
    map_add' := by intros; simp [act,mul_add,Finset.sum_add_distrib] }

def rep (hz : Flat C z) (n : ℕ) (X : ι → A) : End z n :=
  (divisible z n).mapQ (divisible z n) (action C X) (by
    rintro x ⟨w,rfl⟩
    exact ⟨act C X w,act_const (hz.pow n) X w⟩)

lemma rep_apply (hz : Flat C z) (n : ℕ) (X : ι → A) (f : A) :
    rep hz n X (proj z n f) = proj z n (act C X f) := rfl

lemma rep_lie (hz : Flat C z) (n : ℕ) (X Y : ι → A) :
    rep hz n (vfBracket C X Y) = ⁅rep hz n X, rep hz n Y⁆ := by
  apply LinearMap.ext
  intro x
  obtain ⟨f,rfl⟩ := (divisible z n).mkQ_surjective x
  rw [Ring.lie_def, LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply]
  simp only [rep_apply, act_bracket, map_sub]

lemma rep_add (hz : Flat C z) (n : ℕ) (X Y : ι → A) :
    rep hz n (X+Y) = rep hz n X + rep hz n Y := by
  apply LinearMap.ext;intro x
  obtain ⟨f,rfl⟩ := (divisible z n).mkQ_surjective x
  simp only [LinearMap.add_apply, rep_apply, act, Pi.add_apply,
    add_mul, Finset.sum_add_distrib, map_add]

lemma rep_smul (hz : Flat C z) (n : ℕ) (q : ℚ) (X : ι → A) :
    rep hz n (q • X) = q • rep hz n X := by
  apply LinearMap.ext;intro x
  obtain ⟨f,rfl⟩ := (divisible z n).mkQ_surjective x
  simp only [LinearMap.smul_apply, rep_apply, act, Pi.smul_apply,
    smul_mul_assoc, ←Finset.smul_sum, map_smul]

lemma rep_zero (hz : Flat C z) (n : ℕ) : rep hz n 0 = 0 := by
  simpa using rep_smul hz n 0 0

lemma rep_close (hz : Flat C z) {n : ℕ} {X Y : ι → A} (h : Close z n X Y) :
    rep hz n X = rep hz n Y := by
  apply LinearMap.ext;intro x
  obtain ⟨f,rfl⟩ := (divisible z n).mkQ_surjective x
  rw [rep_apply,rep_apply,proj_eq,act,act]
  exact Cong.sum (fun i _ => (h i).mul (Cong.refl _ _ _))

def scaled (hz : Flat C z) (n : ℕ) (X : ι → A) := rep hz n (z • X)

lemma scaled_apply (hz : Flat C z) (n : ℕ) (X : ι → A) (f : A) :
    scaled hz n X (proj z n f) = proj z n (z * act C X f) := by
  rw [scaled,rep_apply,act_mulfield]

lemma scaled_pow (hz : Flat C z) (n : ℕ) (X : ι → A) (k : ℕ) (f : A) :
    (scaled hz n X ^ k) (proj z n f) = proj z n (z^k * op C X k f) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, ih, scaled_apply, act_const (hz.pow k), op_succ,
      pow_succ', mul_assoc]

theorem scaled_nil (hz : Flat C z) (n : ℕ) (X : ι → A) : scaled hz n X ^ n = 0 := by
  apply LinearMap.ext;intro x
  obtain ⟨f,rfl⟩ := (divisible z n).mkQ_surjective x
  rw [scaled_pow]
  exact (Submodule.Quotient.mk_eq_zero _).mpr (dvd_mul_right _ _)

theorem action_taylor (hz : Flat C z) (n : ℕ) (X : ι → A) (f : A) :
    exp (-scaled hz n X) (proj z n f) = proj z n (taylor C z n X f) := by
  rw [exp_eq_sum (show (-scaled hz n X)^n = 0 from by
    rw [←neg_one_smul ℚ (scaled hz n X),smul_pow,scaled_nil,smul_zero]), LinearMap.sum_apply, taylor, map_sum]
  apply Finset.sum_congr rfl
  intro k _
  have e : (-scaled hz n X)^k = ((-1:ℚ)^k) • (scaled hz n X)^k := by
    rw [←smul_pow, neg_one_smul]
  rw [e,LinearMap.smul_apply,LinearMap.smul_apply,scaled_pow,←map_smul,←map_smul,
    smul_smul,coef,div_eq_mul_inv,mul_comm ( (-1:ℚ)^k),mul_smul_comm]

end HaefligerThurston.Evaluation
