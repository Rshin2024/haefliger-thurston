import WallTestRise

/-! The filtration retraction has linear occurrence cost, with
a per-degree constant determined by the vertical and row estimates. -/
noncomputable section
namespace HaefligerThurston.Wall.Tuples
open Finsupp HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples Tensor
variable {F G I J : Type} [Monoid F] [Monoid G] {h : I → ℕ} {l : J → ℕ}
    {n m p q d r k u v : ℕ} 

namespace Test
variable {S : Test I F} {T : Test J G} {x : Col I F} {y : Col J G}
    {X : Matrix (shape F) h} {Y : Matrix (shape G) l} 
    {s : Mark X} {t : Mark Y} {A : Contraction s} {B : Contraction t}

open SplitColumns
variable {P : Projector F} {g : ℕ}

variable (e : restricts h P X)

def qCost (p d g : ℕ) := 1 + g*diffCost (p+1) d + diffCost (p+1) d*g

lemma q_bound (a : S.rises P p g) (b : S.rows X (p+1) d)
    (t : n ≤ p) (w : S.list h k n m x) :
    S.list h (k+2) n (m*qCost p d g) ((move h P X e).q x) := by
  have t' : n ≤ p+1 := by omega
  have u := many_boundary b (Nat.succ_le_succ t) (v_bound a t w)
  have v : S.list h (k+2) n (m*diffCost (p+1) d*g) (vertical P h (X.d x)) := by
    cases n with
    | zero => rw [Matrix.d,total_bottom X.small (list_grade w),map_zero];exact Terms.empty
    | succ n => exact v_bound a (Nat.le_of_succ_le t) (many_boundary b t' w)
  rw [qCost,Nat.mul_add,Nat.mul_add,mul_one,←mul_assoc,←mul_assoc m (diffCost _ _)]
  exact ((raise (Nat.le_add_right _ 2) w).sub u).sub v

def passCost (p d g j : ℕ) := (qCost p d g+g)^j

lemma pass_bound (a : S.rises P p g) (b : S.rows X (p+1) d)
    (t : n ≤ p) (w : S.list h k n m x) (j : ℕ) :
    S.list h (k+2*j) n (m*passCost p d g j) ((move h P X e).step j x) ∧
    S.list h (k+2*j) (n+1) (m*passCost p d g j) ((move h P X e).walk j x) := by
  induction j with
  | zero =>
    rw [Retreat.step_zero,Retreat.walk_zero,passCost,pow_zero,mul_one,mul_zero,add_zero]
    exact ⟨w,Terms.empty⟩
  | succ j ih =>
    obtain ⟨f,y⟩ := ih
    rw [show passCost p d g (j+1) = passCost p d g j*(qCost p d g +g) by
      unfold passCost;rw [pow_succ],←mul_assoc,Nat.mul_succ,←add_assoc,
      Retreat.step_succ,Retreat.walk_succ]
    refine ⟨(q_bound e a b t f).enlarge (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)),?_⟩
    have hq : 1 ≤ qCost p d g := by unfold qCost;omega
    have z := Nat.mul_le_mul_left (m*passCost p d g j) hq
    rw [mul_one] at z
    rw [Nat.mul_add]
    exact raise (Nat.le_add_right _ 2) ((y.enlarge z).add (v_bound a t f))

end Test
end HaefligerThurston.Wall.Tuples
