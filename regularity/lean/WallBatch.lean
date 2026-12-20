import WallRelativeFill

/-! A common exponent bounds the number of level increases and a
polynomial in an arbitrary integer cutoff M. This convention makes
composition additive in the exponents. -/
noncomputable section
namespace HaefligerThurston.Wall.Tuples
open Finsupp HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples Tensor
variable {G B I J : Type} [Monoid G] [Monoid B]
    {h : I → ℕ} {l : J → ℕ} {n m r k q p : ℕ}
    {X : Matrix (shape G) l} {Y : Matrix (shape B) h}
    {φ : Map (shape G) (shape B)}

variable {M t w v a d : ℕ} {S : Test I B} {T : Test J G}

namespace Test
variable {x y : Col I B} {z : Col J G}

def batch (S : Test I B) (h : I → ℕ) (M k n t : ℕ) (x : Col I B) :=
  S.list h (k+t) n ((M+2)^t) x

lemma batch_zero (S : Test I B) (h : I → ℕ) (M k n t : ℕ) :
    S.batch h M k n t 0 := Terms.empty

lemma start (u : S.item h k n x) (M : ℕ) : S.batch h M k n 0 x := by
  rw [batch,pow_zero]
  exact Terms.single u

lemma promoted (e : t ≤ v) (u : S.batch h M k n t x) :
    S.batch h M k n v x :=
  raise_cost (Nat.add_le_add_left e _) (Nat.pow_le_pow_right (by omega) e) u

lemma joinCost (M t v : ℕ) : (M+2)^t+(M+2)^v ≤ (M+2)^(t+v+1) := by
  rw [pow_succ]
  apply le_trans _ (Nat.mul_le_mul_left _ (show 2 ≤ M+2 by omega))
  rw [mul_two]
  exact Nat.add_le_add (Nat.pow_le_pow_right (by omega) (by omega))
    (Nat.pow_le_pow_right (by omega) (by omega))

lemma sum (u : S.batch h M k n t x) (b : S.batch h M k n v y) :
    S.batch h M k n (t+v+1) (x+y) :=
  (Terms.add (raise (show k+t ≤ k+(t+v+1) by omega) u)
    (raise (by omega) b)).enlarge (joinCost _ _ _)

lemma sub (u : S.batch h M k n t x) (b : S.batch h M k n v y) :
    S.batch h M k n (t+v+1) (x-y) := by
  rw [sub_eq_add_neg]
  exact sum u (show S.batch h M k n v (-y) from Terms.neg b)

lemma through (u : S.batch h M k n t x) (f : Col I B →+ Col J G)
    (a : ∀ y, S.item h (k+t) n y → T.batch l M (k+t) m v (f y)) :
    T.batch l M k m (t+v) (f x) := by
  rw [batch,←add_assoc,pow_add]
  exact Terms.map u f a

lemma batch_grade (u : S.batch h M k n t x) : x ∈ graded (shape B) h n := list_grade u

def limited (S : Test I B) (h : I → ℕ) (g : I → Col I B) (M p t : ℕ) :=
  ∀ k i, h i ≤ p → S.label k i → S.batch h M k (h i-1) t (g i)

def quick (S : Test I B) (Y : Matrix (shape B) h) (u : Y.Filler) (M p t : ℕ) :=
  ∀ k n, n ≤ p → ∀ x, S.item h k n x → S.batch h M k (n+1) t (u.value n x)

lemma limited_more {g : I → Col I B} (u : S.limited h g M p t) (e : t ≤ v) :
    S.limited h g M p v := fun k i c d => promoted e (u k i c d)

lemma quick_more {u : Y.Filler} (b : S.quick Y u M p t) (e : t ≤ v) :
    S.quick Y u M p v := fun k n c x l => promoted e (b k n c x l)

end Test
end HaefligerThurston.Wall.Tuples
