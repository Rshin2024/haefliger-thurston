import PairedStar

/-! A horizontal positive primitive has a width exponent depending on
the number of total heights and the input differential estimate. -/
noncomputable section
namespace HaefligerThurston.Wall.Tuples.Paired
open Finsupp hiding some
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open Tensor Relative
variable {G I J : Type} [Group G] {h : I → ℕ} {l : J → ℕ}
    {p q n m k r : ℕ} {X : Matrix (shape G) h} {Y : Matrix (shape G) l}
    {x : Col I G} {y : Col J G} {z : Col (I × J) G}

open Bridge

open Coords
open scoped Classical
variable {i : I} {v u : List G} {a b : G}

open Bridge.Scale
variable {R : Scale G} {S : Tags I} {V : Tags J} {τ : I → Bool}
    {t s : Pin I G}


lemma rest_bound (a : R.Rows S h τ X.row p r) (e : R.Room p) (f : WalkFine R)
    (t : n < p) (u : R.batch S h τ k false n x) :
    R.batch S h τ (k+(r+5)) false n (rest X x) := by
  have b := a.many_d X.small (piece_bound f u) e t
  rw [rest,Matrix.d,show k+(r+5)=k+1+r+3+1 by omega]
  exact (u.inc (by omega)).sub b

theorem horizontal_bound (a : R.Rows S h τ X.row p r) (e : R.Room p) (f : WalkFine R)
    (t : n < p) (u : R.batch S h τ k false n x) (j : ℕ) :
    R.batch S h τ (k+(r+6)*j) false (n+1) (horizontal X j x) := by
  induction j generalizing x k with
  | zero => exact Terms.empty
  | succ j ih =>
    have c := ih (rest_bound a e f t u)
    rw [horiz_step,show k+(r+6)*(j+1)=k+(r+5)+(r+6)*j+1 by rw [Nat.mul_succ];omega]
    exact ((piece_bound f u).inc (by omega)).add c

end HaefligerThurston.Wall.Tuples.Paired
