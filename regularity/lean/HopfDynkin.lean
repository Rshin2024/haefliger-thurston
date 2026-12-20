import HopfTree
import HopfODE

/-!
# A universal, normalized finite Lie polynomial

Iteration of the Euler equation is performed on lists of rational Lie
terms. The same list works in every associative algebra with the given
word-length bound.
-/

noncomputable section
namespace HaefligerThurston.Hopf.Dynkin
open IsNilpotent
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type} [Ring A] [Algebra ℚ A]
  {x y z w : A} {n m k : ℕ}


def Xs : Combo := [(1,.first)]
def Ys : Combo := [(1,.second)]

def step (m : ℕ) (s : Terms) : Terms :=
  divide (series 1 Xs Ys m ++ times (-1) (series 2 (full s) (full (raised s)) m))

def build (m : ℕ) : ℕ → Terms
  | 0 => []
  | i+1 => step m (build m i)

lemma step_equation (E : Euler x y n) (m : ℕ) (s : Terms) :
    E.D (law (step m s) x y) =
      x+y+tail 1 m x y - tail 2 m (law s x y) (E.D (law s x y)) := by
  rw [E.law_apply,E.law_apply,step,raise_divide,law,correction_append,correction_times,
    correction_series,correction_series,eval_full,eval_full]
  have hx : eval x y Xs = x := by simp [Xs,eval,Term.eval]
  have hy : eval x y Ys = y := by simp [Ys,eval,Term.eval]
  rw [hx,hy,neg_smul,one_smul,← add_assoc,sub_eq_add_neg]

def polynomial (n : ℕ) := build (2*n+1) (n+1)

theorem solve (E : Euler x y n) :
    exp (law (polynomial n) x y) = exp x * exp y := by
  apply E.iterate_solve (by omega : 2*n ≤ 2*n+1+2)
    (fun i => law (build (2*n+1) i) x y) (fun i => depth_law _ _ _)
  intro i
  exact step_equation E _ _

lemma quad_append (s t : Terms) : quadratic (s ++ t) = quadratic s + quadratic t := by
  induction s with
  | nil => simp [quadratic]
  | cons a s ih =>
    obtain ⟨q,u,v⟩ := a
    rw [List.cons_append,quadratic,quadratic,ih,add_assoc]

lemma quad_times (q : ℚ) (s : Terms) : quadratic (times q s) = q * quadratic s := by
  induction s with
  | nil => simp [times,weight,quadratic]
  | cons a s ih =>
    obtain ⟨r,u,v⟩ := a
    unfold times at *
    rw [weight,quadratic,quadratic,ih]
    ring

lemma degree_two (u v : Term) :
    (size (Term.bracket u v):ℚ)⁻¹ * quadraticPair u v = quadraticPair u v / 2 := by
  cases u <;> cases v <;> norm_num [quadraticPair,size]

lemma quad_divide (s : Terms) : quadratic (divide s) = quadratic s / 2 := by
  induction s with
  | nil => simp [divide,weight,quadratic]
  | cons a s ih =>
    obtain ⟨q,u,v⟩ := a
    unfold divide at *
    rw [weight,quadratic,quadratic,ih,mul_assoc,degree_two]
    ring

lemma quad_row_nested (q : ℚ) (u : Term) (s : Terms) :
    quadratic (row q u (nested s)) = 0 := by
  induction s with
  | nil => rfl
  | cons t s ih =>
    obtain ⟨r,v,w⟩ := t
    rw [nested,row,quadratic,ih]
    cases u <;> simp [quadraticPair]

lemma quad_row_bracket (q : ℚ) (u v : Term) (s : Combo) :
    quadratic (row q (Term.bracket u v) s) = 0 := by
  induction s with
  | nil => rfl
  | cons t s ih =>
    obtain ⟨r,w⟩ := t
    rw [row,quadratic,ih]
    cases w <;> simp [quadraticPair]

lemma quad_cross_right (s : Combo) (t : Terms) : quadratic (cross s (nested t)) = 0 := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    obtain ⟨q,u⟩ := a
    rw [cross,quad_append,quad_row_nested,ih,zero_add]

lemma quad_cross_left (s : Terms) (t : Combo) : quadratic (cross (nested s) t) = 0 := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    obtain ⟨q,u,v⟩ := a
    rw [nested,cross,quad_append,quad_row_bracket,ih,zero_add]

lemma quad_series (r : ℕ) (s t : Combo) (m : ℕ) :
    quadratic (series r s t (m+1)) = cf r * quadratic (cross s t) := by
  induction m with
  | zero =>
    rw [series,series,List.nil_append,quad_times,ad,zero_add]
  | succ m ih =>
    rw [series,quad_append,quad_times,ad,quad_cross_right,mul_zero,add_zero,ih]

lemma quad_full (s t : Terms) : quadratic (cross (full s) (full t)) = 0 := by
  rw [full,full,cross,cross,quad_append,quad_append,quad_cross_left]
  simp [row,quadratic,quad_row_nested,quadraticPair]

lemma step_normalized (m : ℕ) (s : Terms) : Normalized (step (m+1) s) := by
  rw [Normalized,step,quad_divide,quad_append,quad_times,quad_series,quad_series,quad_full]
  norm_num [Xs,Ys,cf,cross,row,quadratic,quadraticPair]

theorem normalized (n : ℕ) : Normalized (polynomial n) := by
  rw [polynomial,build]
  exact step_normalized _ _

end HaefligerThurston.Hopf.Dynkin
