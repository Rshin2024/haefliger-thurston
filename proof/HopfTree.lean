import HopfLeading
import HopfPower

/-!
# Finite lists of Lie monomials and the Euler inverse

The recursive construction uses only rational coefficients and the two
letters. Each correction contains a bracket. Integration for the Euler
operator divides its coefficient by the number of leaves.
-/

noncomputable section
namespace HaefligerThurston.Hopf.Dynkin
open IsNilpotent
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type} [Ring A] [Algebra ℚ A]
  {x y z w : A} {n m k : ℕ}


def size : Term → ℕ
  | .first => 1
  | .second => 1
  | .bracket u v => size u + size v

lemma size_pos (t : Term) : 0 < size t := by
  induction t with
  | first | second => exact Nat.zero_lt_one
  | bracket u v hu hv => rw [size]; omega

def weight (p : ℕ → ℚ) : Terms → Terms
  | [] => []
  | (q,u,v)::ts => (q * p (size (.bracket u v)),u,v) :: weight p ts

def raised (ts : Terms) := weight (fun n => n) ts
def divide (ts : Terms) := weight (fun n => (n:ℚ)⁻¹) ts
def times (q : ℚ) (ts : Terms) := weight (fun _ => q) ts

lemma raise_divide (ts : Terms) : raised (divide ts) = ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    obtain ⟨c,u,v⟩ := t
    have hp : (size (.bracket u v):ℚ) ≠ 0 := by exact_mod_cast (size_pos _).ne'
    unfold raised divide at *
    rw [weight,weight,ih,mul_assoc,inv_mul_cancel₀ hp,mul_one]

lemma correction_append (x y : A) (s t : Terms) :
    correction x y (s++t) = correction x y s + correction x y t := by
  induction s with
  | nil => simp [correction]
  | cons a s ih =>
    obtain ⟨q,u,v⟩ := a
    rw [List.cons_append,correction,correction,ih,add_assoc]

lemma correction_times (x y : A) (q : ℚ) (s : Terms) :
    correction x y (times q s) = q • correction x y s := by
  induction s with
  | nil => exact (smul_zero _).symm
  | cons a s ih =>
    obtain ⟨r,u,v⟩ := a
    unfold times at *
    rw [weight,correction,correction,ih,smul_add,smul_smul,mul_comm q r]

lemma Euler.euler_lie (E : Euler x y n) (a b : A) :
    E.D ⁅a,b⁆ = ⁅E.D a,b⁆ + ⁅a,E.D b⁆ := by
  rw [Ring.lie_def,Ring.lie_def,Ring.lie_def,map_sub,E.deriv _ _,E.deriv _ _]
  abel

lemma Euler.term (E : Euler x y n) (u : Term) :
    E.D (u.eval x y) = (size u:ℚ) • u.eval x y := by
  induction u with
  | first => simp [size,Term.eval,E.first]
  | second => simp [size,Term.eval,E.second]
  | bracket u v hu hv =>
    rw [Term.eval, E.euler_lie, hu, hv, smul_lie, lie_smul, ← add_smul, size, Nat.cast_add]

lemma Euler.terms (E : Euler x y n) (s : Terms) :
    E.D (correction x y s) = correction x y (raised s) := by
  induction s with
  | nil => exact map_zero _
  | cons a s ih =>
    obtain ⟨q,u,v⟩ := a
    unfold raised at *
    rw [weight,correction,correction,map_add,map_smul,ih]
    rw [show E.D ⁅u.eval x y,v.eval x y⁆ =
      (size (.bracket u v):ℚ) • ⁅u.eval x y,v.eval x y⁆ from E.term (.bracket u v),smul_smul]

lemma Euler.law_apply (E : Euler x y n) (s : Terms) :
    E.D (law s x y) = law (raised s) x y := by
  rw [law,law,map_add,map_add,E.first,E.second,E.terms]

lemma depth_term (x y : A) (u : Term) : u.eval x y ∈ depth x y 1 := by
  induction u with
  | first => exact left_mem _ _
  | second => exact right_mem _ _
  | bracket u v hu hv => exact depth_anti (by decide : 1 ≤ 1+1) (depth_lie hu hv)

lemma depth_correction (x y : A) (s : Terms) : correction x y s ∈ depth x y 1 := by
  induction s with
  | nil => exact Submodule.zero_mem _
  | cons t s ih =>
    obtain ⟨q,u,v⟩ := t
    exact Submodule.add_mem _ (Submodule.smul_mem _ q (depth_term x y (.bracket u v))) ih

lemma depth_law (x y : A) (s : Terms) : law s x y ∈ depth x y 1 :=
  Submodule.add_mem _ (Submodule.add_mem _ (left_mem _ _) (right_mem _ _)) (depth_correction _ _ _)

abbrev Combo := List (ℚ × Term)

def eval (x y : A) : Combo → A
  | [] => 0
  | (q,u)::ts => q • u.eval x y + eval x y ts

def nested : Terms → Combo
  | [] => []
  | (q,u,v)::ts => (q,.bracket u v) :: nested ts

def full (ts : Terms) : Combo := (1,.first)::(1,.second)::nested ts

lemma eval_nested (x y : A) (ts : Terms) : eval x y (nested ts) = correction x y ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    obtain ⟨q,u,v⟩ := t
    rw [nested,eval,correction,Term.eval,ih]

lemma eval_full (x y : A) (ts : Terms) : eval x y (full ts) = law ts x y := by
  simp [full,eval,Term.eval,eval_nested,law,add_assoc]

def row (q : ℚ) (u : Term) : Combo → Terms
  | [] => []
  | (r,v)::ys => (q*r,u,v)::row q u ys

def cross : Combo → Combo → Terms
  | [], _ => []
  | (q,u)::xs, ys => row q u ys ++ cross xs ys

lemma correction_row (x y : A) (q : ℚ) (u : Term) (t : Combo) :
    correction x y (row q u t) = ⁅q • u.eval x y, eval x y t⁆ := by
  induction t with
  | nil => rw [row,correction,eval,lie_zero]
  | cons a t ih =>
    obtain ⟨r,v⟩ := a
    rw [row,correction,eval,ih,lie_add,smul_lie q _ (r • _),lie_smul,smul_smul]

lemma correction_cross (x y : A) (s t : Combo) :
    correction x y (cross s t) = ⁅eval x y s,eval x y t⁆ := by
  induction s with
  | nil => rw [cross,correction,eval,zero_lie]
  | cons a s ih =>
    obtain ⟨q,u⟩ := a
    rw [cross,correction_append,correction_row,ih,eval,add_lie]

def ad (s t : Combo) : ℕ → Terms
  | 0 => cross s t
  | i+1 => cross s (nested (ad s t i))

lemma correction_ad (x y : A) (s t : Combo) (i : ℕ) :
    correction x y (ad s t i) = iter (eval x y s) (eval x y t) (i+1) := by
  induction i with
  | zero => rw [ad,correction_cross,iter,iter]
  | succ i ih => rw [ad,correction_cross,eval_nested,ih,← iter]

def series (r : ℕ) (s t : Combo) : ℕ → Terms
  | 0 => []
  | i+1 => series r s t i ++ times (cf (i+r)) (ad s t i)

lemma correction_series (x y : A) (r : ℕ) (s t : Combo) (i : ℕ) :
    correction x y (series r s t i) = tail r i (eval x y s) (eval x y t) := by
  induction i with
  | zero => simp [series,correction,tail]
  | succ i ih =>
    rw [series,correction_append,correction_times,correction_ad,ih,tail,tail,
      Finset.sum_range_succ]

end HaefligerThurston.Hopf.Dynkin
