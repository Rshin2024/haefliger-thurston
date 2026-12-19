import WallBatchDiff

/-! A single cutoff-independent exponent for the explicit cost
of the central contraction. -/
noncomputable section
namespace HaefligerThurston.Wall.Tuples
open Finsupp HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples Tensor
variable {G B I J : Type} [Monoid G] [Monoid B]
    {h : I → ℕ} {l : J → ℕ} {n m r k q p : ℕ}
    {X : Matrix (shape G) l} {Y : Matrix (shape B) h}
    {φ : Map (shape G) (shape B)}

variable {M t w v a d : ℕ} {S : Test I B} {T : Test J G}

namespace Test

def small (M v a : ℕ) := a ≤ (M+2)^v

lemma small.fixed (M a : ℕ) : small M a a := constant_le _ _

lemma small.add {b : ℕ} (x : small M v a) (y : small M t b) : small M (v+t+1) (a+b) :=
  (Nat.add_le_add x y).trans (joinCost M v t)

lemma small.mul {b : ℕ} (x : small M v a) (y : small M t b) : small M (v+t) (a*b) :=
  (Nat.mul_le_mul x y).trans_eq (pow_add _ v t).symm

lemma small.pow (x : small M v a) (n : ℕ) : small M (v*n) (a^n) :=
  (Nat.pow_le_pow_left x n).trans_eq (pow_mul _ _ _).symm

open Coords.Control

def centralExp (p d v : ℕ) : ℕ :=
  let g := p+1+(v+2^(p+1))
  let a := diffCost (p+1) d
  let q := 1+(g+a)+1+(a+g)+1
  let u := nodePass p d
  u+(u+(q+g+1)*(p+1))+1

lemma central_cost (p d : ℕ) (e : small M v w) :
    small M (centralExp p d v) (rate p d w) := by
  have g := (small.fixed M (p+1)).mul (e.mul (small.fixed M (2^(p+1))))
  have a := small.fixed M (diffCost (p+1) d)
  have q := ((small.fixed M 1).add (g.mul a)).add (a.mul g)
  have u := small.fixed M (nodePass p d)
  exact u.add (u.mul ((q.add g).pow (p+1)))

lemma small.bigger (x : small M v a) (e : v ≤ t) : small M t a :=
  le_trans x (Nat.pow_le_pow_right (by omega) e)

end Test
end HaefligerThurston.Wall.Tuples
