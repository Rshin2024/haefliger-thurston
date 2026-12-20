import PairedDescend

/-! A horizontal primitive with no zero-dimensional coefficients.
All its positive coefficient dimension is available before taking
the quotient by constant translations. -/
noncomputable section
namespace HaefligerThurston.Wall.Tuples.Paired
open Finsupp hiding some
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open Tensor Relative
variable {G I J : Type} [Group G] {h : I → ℕ} {l : J → ℕ}
    {p q n m k r : ℕ} {X : Matrix (shape G) h} {Y : Matrix (shape G) l}
    {x : Col I G} {y : Col J G} {z : Col (I × J) G}

open Bridge

variable (X : Matrix (shape G) h)

def horizontal : ℕ → Col I G → Col I G
  | 0 => fun _ => 0
  | n+1 => fun x => piece h x x + horizontal n (rest X x)

lemma horizontal_zero (n : ℕ) : horizontal X n 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [horizontal,rest,ih]

lemma horiz_step (x : Col I G) (n : ℕ) :
    horizontal X (n+1) x = piece h x x + horizontal X n (rest X x) := rfl

lemma horizontal_degree (a : x ∈ graded (shape G) h n) (r : ℕ) :
    horizontal X r x ∈ graded (shape G) h (n+1) := by
  induction r generalizing x with
  | zero => exact AddSubgroup.zero_mem _
  | succ r ih =>
    rw [horiz_step]
    exact AddSubgroup.add_mem _ (piece_gr x a) (ih (rest_gr X a))

lemma horizontal_low (a : x ∈ low (Normal G) h k) (r : ℕ) :
    horizontal X r x ∈ low (Normal G) h k := by
  induction r generalizing x with
  | zero => exact AddSubgroup.zero_mem _
  | succ r ih =>
    rw [horiz_step]
    have b := piece_low h x a
    exact AddSubgroup.add_mem _ b (ih (AddSubgroup.sub_mem _ a (total_low _ X.small b)))

def Protected (d : I → ℕ) (X : Matrix (shape G) h) :=
  ∀ k, ∀ x ∈ low (Normal G) d k, X.d x ∈ low (Normal G) d k

lemma horizontal_keeps {d : I → ℕ} (u : Protected d X)
    (a : x ∈ low (Normal G) d k) (r : ℕ) : horizontal X r x ∈ low (Normal G) d k := by
  induction r generalizing x with
  | zero => exact AddSubgroup.zero_mem _
  | succ r ih =>
    rw [horiz_step]
    have b := piece_low h x a
    exact AddSubgroup.add_mem _ b (ih (AddSubgroup.sub_mem _ a (u _ _ b)))

theorem horizontal_fill (a : x ∈ graded (shape G) h n) (p : k ≤ n)
    (b : x ∈ low (Normal G) h k) (e : X.d x = 0) :
    X.d (horizontal X k x) = x := by
  induction k generalizing x with
  | zero => rw [low_zero b,horizontal_zero,map_zero]
  | succ k ih =>
    have f : X.d (rest X x) = 0 := by rw [rest,map_sub,X.square,e,sub_zero]
    rw [horiz_step,map_add,ih (rest_gr X a) (by omega) (old_eq X a b p e) f,
      rest,add_sub_cancel]

end HaefligerThurston.Wall.Tuples.Paired
