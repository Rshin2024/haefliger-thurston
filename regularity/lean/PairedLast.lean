import PairedRound

/-! The last face has a different right normalization factor.
All other faces are already normalized. -/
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

def finish (g : G) : Raw G →+ Raw G := FreeAbelianGroup.lift (fun v => word (v ++ [g]))

omit [Group G] in
lemma finish_word (g : G) (v : List G) : finish g (word v) = word (v++[g]) :=
  FreeAbelianGroup.lift_apply_of _ _

omit [Group G] in
lemma finish_prepend (g b : G) (z : Raw G) : finish g (prepend b z) =
    prepend b (finish g z) := by
  induction z using FreeAbelianGroup.induction_on with
  | zero => simp
  | of v =>
    change finish g (prepend b (word v)) = _
    rw [prepend_word,finish_word,finish_word,prepend_word];rfl
  | neg _ ih => simp only [map_neg,ih]
  | add _ _ ih ik => simp only [map_add,ih,ik]

omit [Group G] in
lemma finish_faces (g : G) (v : List G) :
    faces (v++[g]) = finish g (faces v) + sign _ v.length (word v) := by
  induction v with
  | nil => simp [faces]
  | cons x xs ih =>
    rw [List.cons_append,faces_cons,ih,faces_cons,map_sub,finish_word,
      finish_prepend,List.length_cons,sign_succ,map_add,sign_natural,
      prepend_word,sub_add_eq_sub_sub,sub_eq_add_neg _ (sign _ _ _)]

def headFaces (v : List G) := Tuples.q G (finish 1 (faces v))

lemma at_fin (u : last v=1) : v = v.dropLast ++ [1] ∨ v=[] := by
  by_cases e : v=[]
  · exact .inr e
  left
  have w := List.dropLast_append_getLast e
  have q : v.getLast e = 1 := by
    rw [←u,last]
    conv_rhs => rw [←w,List.getLastD_concat]
  rw [←q,w]

lemma split_face (v : List G) :
    d G (simplex (v++[1])) = headFaces v + sign _ v.length (simplex v) := by
  rw [simplex,d_q,boundary_word,finish_faces,map_add,sign_natural]
  rfl

end HaefligerThurston.Wall.Tuples.Paired
