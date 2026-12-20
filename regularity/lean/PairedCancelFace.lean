import PairedCancelProduct

/-! All faces except the last have identical normalization factors.
Their images agree modulo positive coefficient terms. -/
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


def readFaces (i : I) (f : G → G) : Raw G →+ Col I G :=
  (singleAddHom i).comp ((Tuples.q G).comp ((finish 1).comp (reindex f)))

lemma readFaces_word (i : I) (f : G → G) (v : List G) :
    readFaces i f (word v) = atList i (v.map f ++ [1]) := by
  simp only [readFaces,AddMonoidHom.comp_apply,reindex_word,finish_word];rfl

lemma readFaces_faces (i : I) (f : G → G) (v : List G) :
    readFaces i f (faces v) = single i (headFaces (v.map f)) := by
  simp only [readFaces,AddMonoidHom.comp_apply,reindex_faces];rfl

include step M t in
lemma cancel_head (e : h i + v.length = n) (s : P.inside v) :
    F (single i (headFaces v)) - F (single i (headFaces (v.map P.P.f))) ∈
      low (Normal G) (totalHeight h l) n := by
  have k : (F.comp (readFaces i id) - F.comp (readFaces i P.P.f)) (faces v) ∈
      low (Normal G) (totalHeight h l) n := by
    apply map_words _ (faces_words v)
    intro z a
    simp only [AddMonoidHom.sub_apply,AddMonoidHom.comp_apply,readFaces_word,List.map_id]
    exact M _ (step.old t) _ _ (by rw [List.length_append,List.length_singleton,a.length,e])
      (snoc_last _ _) (snoc_last _ _) (step.face_snoc (fun x hx => s x (a.mem hx)))
  simpa only [AddMonoidHom.sub_apply,AddMonoidHom.comp_apply,readFaces_faces,List.map_id] using k

include step M t g in
lemma cancel_last (e : h i + v.length = n) (s : P.inside v) :
    F (atList i v) - F (atList i (v.map P.P.f)) -
      (shift (last v) (F (atList i (normal v))) -
       shift (P.P.f (last v)) (F (atList i (normal v)))) ∈
      low (Normal G) (totalHeight h l) n := by
  have k := M i (step.old t) _ _ (by rw [normal_length,e])
    (normal_last _) (normal_last _) (step.face_list s)
  have w := act_low (simplex [P.P.f (last v)]) k
  change shift _ (_-_) ∈ _ at w
  rw [g.right.restore i v,g.right.restore i (v.map P.P.f),P.P.at_end]
  rw [map_sub] at w
  rwa [sub_sub_sub_cancel_left]

end HaefligerThurston.Wall.Tuples.Paired
