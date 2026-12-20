import CutWindow

/-! Two differentials on the augmented list of sheet coordinates. -/
noncomputable section
namespace HaefligerThurston.Sheets
open Wall Paths Cut Refinement Refinement.Tuples Finsupp
variable {I B A M : Type} [Ring A] [AddCommGroup M] {D : DGA A}
    {L : Shape D} {h : I → ℕ} {n k m c : ℕ}
    {W : Left L M} {X : Matrix L h} {lev : I → ℕ}
    {v : Col B I M} {l : List B} {i : I}

def horizontal (B I M : Type) [AddCommGroup M] : Col B I M →+ Col B I M :=
  liftAddHom (fun q => (cross (faces q.1)).comp (singleAddHom q.2))

def vertical (W : Left L M) (X : Matrix L h) (B : Type) :=
  run W X B - horizontal B I M

lemma horiz_one (l : List B) (i : I) (z : M) :
    horizontal B I M (single (l,i) z) = cross (faces l) (single i z) :=
  liftAddHom_apply_single _ _ _

lemma horiz_line (l : List B) (x : I →₀ M) :
    horizontal B I M (line l x) = cross (faces l) x := by
  induction x using Finsupp.induction with
  | zero => simp
  | single_add i z _ _ _ ih =>
    rw [map_add,map_add,line_one,horiz_one,ih,map_add]

lemma vert_line (W : Left L M) (X : Matrix L h) (l : List B) (x : I →₀ M) :
    vertical W X B (line l x) = line l (sign _ l.length (W.run X x)) := by
  rw [vertical,AddMonoidHom.sub_apply,Cut.run_line,horiz_line,add_sub_cancel_left]

lemma vert_one (W : Left L M) (X : Matrix L h) (l : List B) (i : I) (z : M) :
    vertical W X B (single (l,i) z) =
      single (l,i) (sign _ (l.length+h i) (W.d z)) +
        line l (sign _ l.length (W.attach (X.row i) z)) := by
  rw [vertical,AddMonoidHom.sub_apply,Cut.run_single,horiz_one,add_assoc,add_sub_cancel_left]

lemma horiz_square (x : Col B I M) : horizontal B I M (horizontal B I M x) = 0 := by
  refine each_eq (v:=x) ((horizontal ..).comp (horizontal ..)) 0 ?_
  rintro ⟨l,i⟩ _
  rw [AddMonoidHom.comp_apply,horiz_one,AddMonoidHom.zero_apply]
  have e : ∀ z : I →₀ M, horizontal B I M (cross (faces l) z) = 0 := by
    intro z
    have b := face_rule l z (horizontal B I M) ((tensor z).comp (boundary B))
      (by intro t _;rw [horiz_line,AddMonoidHom.comp_apply,boundary_word];rfl)
    rw [b,AddMonoidHom.comp_apply,boundary_faces,map_zero]
  exact e _

lemma vert_square (W : Left L M) (X : Matrix L h) (x : Col B I M) :
    vertical W X B (vertical W X B x) = 0 := by
  refine each_eq (v:=x) ((vertical W X B).comp (vertical W X B)) 0 ?_
  rintro ⟨l,i⟩ _
  rw [AddMonoidHom.comp_apply,←line_one,vert_line,vert_line,
    sign_natural _ (W.run X),W.run_sq,map_zero,map_zero,map_zero,AddMonoidHom.zero_apply]

lemma sum_diff (W : Left L M) (X : Matrix L h) (x : Col B I M) :
    run W X B x = horizontal B I M x + vertical W X B x := by
  rw [vertical,AddMonoidHom.sub_apply,add_sub_cancel]

lemma commute_diff (W : Left L M) (X : Matrix L h) (x : Col B I M) :
    horizontal B I M (vertical W X B x) = -vertical W X B (horizontal B I M x) := by
  have e := W.run_sq (matrix X B) x
  change run W X B (run W X B x) = 0 at e
  rw [sum_diff,sum_diff,map_add,map_add,horiz_square,vert_square,zero_add,add_zero] at e
  exact eq_neg_of_add_eq_zero_left e

end HaefligerThurston.Sheets
