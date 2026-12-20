import PairedCancelFace

/-! Only the last-face difference remains after projecting to
coefficient dimension zero. -/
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

variable {α : Mark Y} {A : Contraction α} {F : Link I J G} {w : Total I J G}

variable {P Q : Palette I G} (step : Step X P Q)

variable (g : Ready X A F n) (M : Matched h l F n Q)
    (t : i ∈ P.tag) (s : P.inside v) (b' : last v=1) (c : h i + v.length=n+1)


def jump (F : Link I J G) (P : G → G) (i : I) (v : List G) :=
  shift (last v) (F (atList i (normal v))) -
    shift (P (last v)) (F (atList i (normal v)))

lemma expand (X : Matrix (shape G) h) (F : Link I J G) (i : I) (v : List G) :
    F (X.d (atList i (v++[1]))) =
      sign _ (h i) (F (single i (headFaces v))) +
      sign _ (h i + v.length) (F (atList i v)) +
      F (Wall.act (simplex (v++[1])) (X.row i)) := by
  rw [atList,Matrix.d,total_single,map_add]
  change F (single i (sign _ (h i) (d G (simplex (v++[1]))))) + _ = _
  rw [split_face,map_add,Finsupp.single_add,map_add,sign_column,sign_natural,
    sign_column,sign_natural,sign_column,sign_natural,Grading.sign_compose]
  rfl

lemma recombine {R : Type} [AddCommGroup R] {P : AddSubgroup R}
    {a a' b b' c c' z z' : R} (u : a-a'+(b-b'-(z-z'))+(c-c') ∈ P) :
    (a+b+c)-(a'+b'+c')-(z-z') ∈ P := by
  convert u using 1
  abel

include step M t g in
lemma cancellation (e : h i + v.length = n) (s : P.inside v) :
    F (X.d (atList i (v++[1]) - atList i ((v++[1]).map P.P.f))) -
      sign _ n (jump F P.P.f i v) ∈ low (Normal G) (totalHeight h l) n := by
  have u : P.inside (v++[1]) := by
    intro x hx
    rcases List.mem_append.mp hx with h|h
    · exact s _ h
    · exact (List.mem_singleton.mp h).symm ▸ P.unit
  have a := sign_mem (h i) (cancel_head step M t e s)
  have b := sign_mem n (cancel_last step g M t e s)
  have d := mixed_all step g M t u (snoc_last _ _) (by
    rw [List.length_append,List.length_singleton];omega)
  have w := AddSubgroup.add_mem _ (AddSubgroup.add_mem _ a b) d
  simp only [map_sub,List.map_append,List.map_singleton,P.P.one] at w
  rw [map_sub,map_sub,List.map_append,List.map_singleton,P.P.one,expand,expand,List.length_map,e,jump,map_sub]
  exact recombine w

end HaefligerThurston.Wall.Tuples.Paired
