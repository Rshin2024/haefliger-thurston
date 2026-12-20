import CutMatrix

/-! The augmented differential on an arbitrary graded left module. -/
noncomputable section
namespace HaefligerThurston.Cut
open Wall Paths Refinement Refinement.Tuples Finsupp Telescope
variable {I B A M N : Type} [Ring A] [AddCommGroup M] [AddCommGroup N]
    {D : DGA A} {L : Shape D} {h : I → ℕ} {n m k r : ℕ}
    {X : Matrix L h} {W : Left L M} {l : List B} {i : I}

variable (W : Left L M) (X : Matrix L h)

abbrev run (W : Left L M) (X : Matrix L h) (B : Type) := W.run (matrix X B)

lemma run_single (l : List B) (i : I) (z : M) :
    run W X B (single (l,i) z) =
      cross (faces l) (single i z) +
        single (l,i) (sign _ (l.length+h i) (W.d z)) +
        line l (sign _ l.length (W.attach (X.row i) z)) := by
  rw [run,W.run_single]
  change single (l,i) (sign _ (degree h (l,i)) (W.d z)) + W.attach (row X (l,i)) z = _
  rw [row]
  dsimp only [degree]
  rw [map_add,AddMonoidHom.add_apply,cross_attach,W.attach_single,W.unit,line,place_attach,
    add_left_comm,←add_assoc]
  have e : W.attach (sign _ l.length (X.row i)) z =
      sign _ l.length (W.attach (X.row i) z) := sign_natural _ (W.atCoeff z) _
  rw [e]

theorem run_formula : Formula (run W X B) (W.run X) := by
  apply Formula.of_one
  intro l i z
  rw [run_single,W.run_single,map_add,sign_single,map_add,line_one,signs,add_assoc]

theorem run_line (l : List B) (y : I →₀ M) :
    run W X B (line l y) = cross (faces l) y + line l (sign _ l.length (W.run X y)) :=
  run_formula W X _ _

lemma run_start (B : Type) (y : I →₀ M) :
    run W X B (line [] y) = line [] (W.run X y) := by
  rw [run_line,faces_nil,map_zero,AddMonoidHom.zero_apply,zero_add,List.length_nil,Refinement.sign_zero]

lemma line_grade (l : List B) {y : I →₀ M} (hy : y ∈ W.totalGrade h n) :
    line l y ∈ W.totalGrade (degree h) (n+l.length) :=
  place_total W (degree_at l) hy

def complex (B : Type) : Differential (Col B I M) := ⟨run W X B,W.run_sq _⟩

end HaefligerThurston.Cut
