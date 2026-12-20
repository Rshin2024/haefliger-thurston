import WallCenterOuter

/-! With a possible one-level loss for each correction, both types
of descent have the same per-term recurrence. -/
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

variable {L : Retreat (SplitColumns.complex h X)}

def lifts (S : Test I F) (L : Retreat (SplitColumns.complex h X)) (p u : ℕ) :=
  ∀ k n m, n ≤ p → ∀ x, S.list h k n m x → S.list h (k+1) (n+1) (m*u) (L.h x)

lemma q_loss (v : S.lifts L p u) (b : S.rows X (p+1) d)
    (t : n ≤ p) (a : S.list h k n m x) :
    S.list h (k+3) n (m*qCost p d u) (L.q x) := by
  have w := many_boundary b (Nat.succ_le_succ t) (v _ _ _ t _ a)
  have e : S.list h (k+3) n (m*diffCost (p+1) d*u) (L.h (X.d x)) := by
    have q : n ≤ p+1 := by omega
    cases n with
    | zero => rw [Matrix.d,total_bottom X.small (list_grade a),map_zero];exact Terms.empty
    | succ n => exact v _ _ _ (Nat.le_of_succ_le t) _ (many_boundary b q a)
  rw [qCost,Nat.mul_add,Nat.mul_add,mul_one,←mul_assoc,←mul_assoc m (diffCost _ _)]
  exact ((raise (Nat.le_add_right _ 3) a).sub w).sub e

lemma walk_loss (v : S.lifts L p u) (b : S.rows X (p+1) d)
    (t : n ≤ p) (a : S.list h k n m x) (j : ℕ) :
    S.list h (k+3*j) n (m*passCost p d u j) (L.step j x) ∧
    S.list h (k+3*j) (n+1) (m*passCost p d u j) (L.walk j x) := by
  induction j with
  | zero =>
    rw [Retreat.step_zero,Retreat.walk_zero,passCost,pow_zero,mul_one,mul_zero,add_zero]
    exact ⟨a,Terms.empty⟩
  | succ j ih =>
    obtain ⟨f,y⟩ := ih
    rw [show passCost p d u (j+1) = passCost p d u j*(qCost p d u +u) by
      unfold passCost;rw [pow_succ],←mul_assoc,Nat.mul_succ,←add_assoc,
      Retreat.step_succ,Retreat.walk_succ]
    refine ⟨(q_loss v b t f).enlarge (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)),?_⟩
    have hq : 1 ≤ qCost p d u := by unfold qCost;omega
    have z := Nat.mul_le_mul_left (m*passCost p d u j) hq
    rw [mul_one] at z
    rw [Nat.mul_add]
    exact (raise (Nat.le_add_right _ 3) (y.enlarge z)).add (raise (by omega) (v _ _ _ t _ f))

lemma pass_mono (p d g : ℕ) : Monotone (passCost p d g) := by
  intro i j e
  exact Nat.pow_le_pow_right (by unfold qCost;omega) e

end Test
end HaefligerThurston.Wall.Tuples
