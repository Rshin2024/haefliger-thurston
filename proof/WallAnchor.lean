import WallHead

/-! Translating a contraction to a reference vertex in the central group. -/
noncomputable section
namespace HaefligerThurston.Wall.Tuples
open Finsupp HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples Tensor
variable {Z B G I J : Type} [Monoid Z] [Monoid B] [Monoid G]
    {h : I → ℕ} {l : J → ℕ} {n m k p r q : ℕ}

namespace Coords
variable (C : Coords Z B G) {X : Matrix (shape Z) h} {s : Mark X}
    {A : Contraction s} {x : Col I Z} {y : Normal B} {z : Col I G}
open SplitColumns
variable {V : Type} [AddCommGroup V]


def shift (z : Z) : Col I Z →+ Col I Z := Wall.act (simplex [z])

lemma shifts (x : Col I Z) {a b : Z} (v : a*b=1) :
    shift b (shift a x) = x := by
  have h : simplex [a]*simplex [b] = simplex [a*b] := mix_vertex (·*·) a b
  rw [shift,shift,acted,h,v]
  exact act_one _

lemma shift_grade (a : Z) (u : x ∈ graded (shape Z) h n) :
    shift a x ∈ graded (shape Z) h n :=
  act_graded u (gen_degree a [])

lemma shift_chain (X : Matrix (shape Z) h) (a : Z) (u : x ∈ graded (shape Z) h n) :
    X.d (shift a x) = shift a (X.d x) := by
  rw [Matrix.d,shift,total_right u]
  change _ + Wall.act (sign _ n (d Z (simplex [a]))) _ = _
  rw [d_point,map_zero,act_zero,add_zero]

lemma shift_eps (s : Mark X) (a : Z) (x : Col I Z) : s.eps (shift a x) = s.eps x := by
  rw [shift,s.eps_act,show (ringData Z).e (simplex [a]) = 1 from eps_point a,mul_one]

def anchor (s : Mark X) (b : B) := shift (C.ref b) s.base

lemma anchor_grade (s : Mark X) (b : B) : C.anchor s b ∈ graded (shape Z) h 0 :=
  shift_grade _ s.base_gr

lemma anchor_eps (s : Mark X) (b : B) : s.eps (C.anchor s b) = 1 := by
  rw [anchor,shift_eps,s.base_eps]

def localH (A : Contraction s) (b : B) :=
  (shift (C.ref b)).comp (A.H.comp (shift (C.anti b)))

lemma local_apply (A : Contraction s) (b : B) (x : Col I Z) :
    C.localH A b x = shift (C.ref b) (A.H (shift (C.anti b) x)) := rfl

lemma local_degree (A : Contraction s) (b : B) (v : x ∈ graded (shape Z) h n) :
    C.localH A b x ∈ graded (shape Z) h (n+1) :=
  shift_grade _ (A.degree (shift_grade _ v))

lemma local_equation (A : Contraction s) (b : B) (v : x ∈ graded (shape Z) h n) :
    X.d (C.localH A b x) + C.localH A b (X.d x) = x - s.eps x • C.anchor s b := by
  rw [local_apply,local_apply,shift_chain X _ (A.degree (shift_grade _ v)),
    ←shift_chain X _ v,←map_add,A.contraction,map_sub,map_zsmul,shift_eps,shifts _ (C.rev b)]
  rfl

end Coords
end HaefligerThurston.Wall.Tuples
