import WallChart
import WallTensorResolution

/-! Splitting the central coefficient as a right scalar multiplication.
The section of sets is used only as an additive map on the chains. -/
noncomputable section
namespace HaefligerThurston.Wall.Tuples
open Finsupp HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples Tensor
variable {Z B G I J : Type} [Monoid Z] [Monoid B] [Monoid G]
    {h : I → ℕ} {l : J → ℕ} {n m k p r q : ℕ}

namespace Coords
variable (C : Coords Z B G) {X : Matrix (shape Z) h} {s : Mark X}
    {A : Contraction s} {x : Col I Z} {y : Normal B} {z : Col I G}


def extendMatrix (X : Matrix (shape Z) h) := X.change (push C.inject)

def origin (b : B) := C.split.symm (1,b)

def embed (I : Type) : Col I Z →+ Col I G := (push C.inject).send

def stack : Col I Z →+ Normal B →+ Col I G where
  toFun x := (actBy (C.embed I x)).comp (induced C.origin)
  map_zero' := by
    apply AddMonoidHom.ext
    intro a
    rw [map_zero,AddMonoidHom.comp_apply,actBy_val,map_zero,AddMonoidHom.zero_apply]
  map_add' x y := by
    apply AddMonoidHom.ext
    intro a
    simp only [map_add,AddMonoidHom.add_apply,AddMonoidHom.comp_apply,actBy_val]

lemma stack_def (x : Col I Z) (a : Normal B) :
    C.stack x a = Wall.act (induced C.origin a) (C.embed I x) := rfl

lemma embed_val (x : Col I Z) (i : I) : C.embed I x i = induced C.inject (x i) :=
  Map.send_coeff _ _ _

lemma embed_one (i : I) (a : Normal Z) :
    C.embed I (single i a) = single i (induced C.inject a) := by
  rw [embed,Map.send,diag_single]
  rfl

lemma stack_pair (a : Normal Z) (b : Normal B) :
    induced C.inject a * induced C.origin b = induced C.split.symm (pair a b) := by
  change product _ _ = _
  rw [product,pair_natural,induced_comp]
  congr 2
  funext p
  exact (C.translate p.1 1 p.2).trans (by rw [mul_one])

lemma stack_one (i : I) (a : Normal Z) (b : Normal B) :
    C.stack (single i a) b = single i (induced C.split.symm (pair a b)) := by
  rw [stack_def,embed_one,act_single,stack_pair]

lemma stack_grade (a : x ∈ graded (shape Z) h n) (b : y ∈ level B m) :
    C.stack x y ∈ graded (shape G) h (n+m) :=
  act_graded ((push C.inject).send_graded a) (induced_level C.origin b)

lemma stack_d (X : Matrix (shape Z) h) (a : x ∈ graded (shape Z) h n) (b : Normal B) :
    (C.extendMatrix X).d (C.stack x b) =
      C.stack (X.d x) b + sign _ n (C.stack x (d B b)) := by
  have w : C.embed I x ∈ graded (shape G) h n := (push C.inject).send_graded a
  have u : (C.extendMatrix X).d (C.embed I x) = C.embed I (X.d x) :=
    (X.passes _ _ (X.changed (push C.inject)) x).symm
  rw [stack_def,Matrix.d,total_right w,←Matrix.d,u,stack_def,stack_def]
  change _ + actBy (C.embed I x) (sign _ n (d G (induced C.origin b))) = _
  rw [sign_natural,induced_chain,actBy_val]

end Coords
end HaefligerThurston.Wall.Tuples
