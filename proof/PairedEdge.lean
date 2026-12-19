import BridgeFine

/-! Multiplication by the edge of normalization factors produces
the required difference without an extra sign. -/
noncomputable section
namespace HaefligerThurston.Wall.Tuples.Paired
open Finsupp hiding some
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open Tensor Relative
variable {G I J : Type} [Group G] {h : I → ℕ} {l : J → ℕ}
    {p q n m k r : ℕ} {X : Matrix (shape G) h} {Y : Matrix (shape G) l}
    {x : Col I G} {y : Col J G} {z : Col (I × J) G}

open Bridge


def edge (a b : G) := simplex [a,b]

lemma d_edge (a b : G) : d G (edge a b) = simplex [b] - simplex [a] := by
  have e := Tuples.contraction a (simplex [b])
  rw [cone_simplex,d_point,map_zero,add_zero,eps_point] at e
  have u : (Tuples.augmentation a).unit 1 = simplex [a] := by
    change Tuples.q G ((1:ℤ) • word [a]) = _
    rw [one_zsmul];rfl
  rw [u] at e
  exact e

lemma edge_grade (a b : G) (u : x ∈ graded (shape G) h n) :
    Wall.act (edge a b) x ∈ graded (shape G) h (n+1) :=
  act_graded u (gen_degree a [b])

open Coords

lemma correction (X : Matrix (shape G) h) (a b : G) (u : x ∈ graded (shape G) h n) :
    X.d (Wall.act (edge a b) x) =
      Wall.act (edge a b) (X.d x) + sign _ n (shift b x - shift a x) := by
  rw [Matrix.d,total_right u]
  change _ + actBy x (sign _ n (d G (edge a b))) = _
  rw [d_edge,sign_natural,map_sub]
  rfl

end HaefligerThurston.Wall.Tuples.Paired
