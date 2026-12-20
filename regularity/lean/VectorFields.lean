import Mathlib.Algebra.Lie.Basic
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# The vector field action in the smooth Haefliger–Thurston manuscript

This file verifies the sign, index order and commutation rules for the
universal first-order action used in the Lie homology calculation.
It is not a formalization of the entire conjecture.
-/

namespace HaefligerThurston

variable {ι A : Type} [Fintype ι] [CommRing A] [Algebra ℚ A]

/-- A finite family of commuting partial derivatives with coordinate elements. -/
structure Chart (ι A : Type) [CommRing A] [Algebra ℚ A] [DecidableEq ι] where
  d : ι → Derivation ℚ A A
  coord : ι → A
  commute : ∀ i j f, d i (d j f) = d j (d i f)
  onCoord : ∀ i j, d i (coord j) = if i = j then 1 else 0

variable [DecidableEq ι] (C : Chart ι A)

def act (X : ι → A) (f : A) : A := ∑ i, X i * C.d i f

def vfBracket (X Y : ι → A) : ι → A :=
  fun i => act C X (Y i) - act C Y (X i)

@[simp] theorem act_coord (X : ι → A) (i : ι) :
    act C X (C.coord i) = X i := by
  simp [act, C.onCoord, mul_ite]

@[simp] theorem act_sub (X : ι → A) (f g : A) :
    act C X (f-g) = act C X f - act C X g := by
  simp only [act, map_sub, mul_sub, Finset.sum_sub_distrib]

private theorem act_act (X Y : ι → A) (f : A) :
    act C X (act C Y f) =
      (∑ j, act C X (Y j) * C.d j f) +
      ∑ i, ∑ j, (X i * Y j) * C.d i (C.d j f) := by
  unfold act
  simp only [map_sum, Derivation.leibniz, smul_eq_mul, Finset.mul_sum,
    Finset.sum_mul, mul_add, Finset.sum_add_distrib]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun j i => X i * C.d i (Y j) * C.d j f)]
  rw [add_comm]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro i _
  all_goals apply Finset.sum_congr rfl; intro j _; ring

theorem act_bracket (X Y : ι → A) (f : A) :
    act C (vfBracket C X Y) f = act C X (act C Y f) - act C Y (act C X f) := by
  have hs : (∑ i, ∑ j, X i * Y j * C.d i (C.d j f)) =
       ∑ i, ∑ j, Y i * X j * C.d i (C.d j f) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    rw [C.commute j i, mul_comm (X j) (Y i)]
  rw [act_act, act_act, hs, add_sub_add_right_eq_sub]
  simp only [act, vfBracket, sub_mul, Finset.sum_sub_distrib]

theorem vf_jacobi (X Y Z : ι → A) :
    vfBracket C (vfBracket C X Y) Z =
    vfBracket C X (vfBracket C Y Z) - vfBracket C Y (vfBracket C X Z) := by
  funext i
  have h := act_bracket C (vfBracket C X Y) Z (C.coord i)
  have h' := act_bracket C X (vfBracket C Y Z) (C.coord i)
  have h'' := act_bracket C Y (vfBracket C X Z) (C.coord i)
  rw [act_coord] at h h' h''
  rw [Pi.sub_apply, h, h', h'']
  simp only [act_bracket, act_sub]
  abel

/-- Interpret an operator-valued tensor by evaluating it on one test input. -/
def rho {U : Type} (P : ι → A) (D : ι → U → A) : ι → U → A :=
  fun i u => act C P (D i u) - ∑ j, C.d j (P i) * D j u

theorem rho_eval {U : Type} (P : ι → A) (D : ι → U → A) (u : U) :
    (fun i => rho C P D i u) = vfBracket C P (fun i => D i u) := by
  funext i
  simp only [rho, vfBracket, act]
  congr 1; apply Finset.sum_congr rfl; intro j _; exact mul_comm _ _

theorem rho_commutator {U : Type} (P Q : ι → A) (D : ι → U → A) :
    rho C (vfBracket C P Q) D = rho C P (rho C Q D) - rho C Q (rho C P D) := by
  funext i u
  have h := vf_jacobi C P Q (fun j => D j u)
  rw [← rho_eval C Q D u, ← rho_eval C P D u, ← rho_eval C _ D u,
      ← rho_eval C P (rho C Q D) u, ← rho_eval C Q (rho C P D) u] at h
  exact congrFun h i

end HaefligerThurston

namespace HaefligerThurston

variable {ι A : Type} [CommRing A] [DecidableEq ι]

/-- The vector field with component f in direction i. -/
def axis (i : ι) (f : A) (j : ι) := if j=i then f else 0

@[simp] theorem axis_same (i : ι) (f : A) : axis i f i = f := by simp [axis]
@[simp] theorem axis_other {i j : ι} (h : j ≠ i) (f : A) : axis i f j = 0 :=
  by simp [axis, h]

@[simp] theorem axis_zero (i : ι) : axis i (0:A) = 0 := by
  funext j; simp [axis]
@[simp] theorem axis_add (i : ι) (f g : A) :
    axis i (f+g) = axis i f + axis i g := by
  funext j; by_cases h : j=i <;> simp [axis,h]
@[simp] theorem axis_sub (i : ι) (f g : A) :
    axis i (f-g) = axis i f - axis i g := by
  funext j; by_cases h : j=i <;> simp [axis,h]
@[simp] theorem axis_neg (i : ι) (f : A) :
    axis i (-f) = -axis i f := by
  funext j; by_cases h : j=i <;> simp [axis,h]

variable [Fintype ι]

theorem axis_sum (X : ι → A) : ∑ i, axis i (X i) = X := by
  funext k; simp [Finset.sum_apply, axis]

variable [Algebra ℚ A] (C : Chart ι A)

@[simp] theorem act_axis (i : ι) (f g : A) :
    act C (axis i f) g = f * C.d i g := by
  simp [act, axis, ite_mul, Finset.sum_ite_eq']

@[simp] theorem act_one (X : ι → A) :
    act C X 1 = 0 := by simp [act]

theorem act_mul (X : ι → A) (f g : A) :
    act C X (f*g) = f * act C X g + g * act C X f := by
  simp only [act, Derivation.leibniz, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro j _; ring

theorem bracket_apply (X Y : ι → A) (i : ι) :
    vfBracket C X Y i = act C X (Y i) - act C Y (X i) := rfl

theorem bracket_axis (i j : ι) (f g : A) :
    vfBracket C (axis i f) (axis j g) =
      axis j (f * C.d i g) - axis i (g * C.d j f) := by
  funext k
  simp only [bracket_apply, act_axis, Pi.sub_apply]
  simp only [axis]
  split_ifs <;> simp

/-- The dual action of a linear field, checking the indices. -/
theorem linear_on_constant (i j k : ι) :
    vfBracket C (axis j (C.coord i)) (axis k 1) =
      if i=k then -axis j 1 else 0 := by
  rw [bracket_axis, C.onCoord]
  by_cases h : i=k
  · subst k; simp
  · simp [h, Ne.symm h]

theorem bracket_const (i : ι) (X : ι → A) :
    vfBracket C (axis i 1) X = fun k => C.d i (X k) := by
  funext k
  rw [bracket_apply, act_axis, one_mul]
  simp only [axis]; split <;> simp [act]

theorem act_mulfield (f : A) (X : ι → A) (v : A) :
    act C (f • X) v = f * act C X v := by
  simp [act, Finset.mul_sum, mul_assoc]

theorem euler_split (Y : ι → A) :
    ((Fintype.card ι + 1 : ℕ) • Y) =
      (∑ i, vfBracket C (axis i 1) (C.coord i • Y)) -
          vfBracket C C.coord Y := by
  funext k
  simp only [Finset.sum_apply, Pi.sub_apply, Pi.smul_apply, bracket_const,
    smul_eq_mul, Derivation.leibniz, C.onCoord, ite_true, mul_one,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ]
  rw [bracket_apply, act_coord]
  unfold act
  rw [add_smul, one_smul]
  abel

end HaefligerThurston
