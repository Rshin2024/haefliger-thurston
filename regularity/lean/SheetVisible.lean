import SheetResolve

/-! The same nearest-stage and augmentation hypotheses after the
exterior resolution. Only the empty sheet lists are visible. -/
noncomputable section
namespace HaefligerThurston.Sheets
open Wall Paths Cut Refinement Refinement.Tuples Finsupp
variable {I B A M : Type} [Ring A] [AddCommGroup M] {D : DGA A}
    {L : Shape D} {h : I → ℕ} {n k m c : ℕ}
    {W : Left L M} {X : Matrix L h} {lev : I → ℕ}
    {v : Col B I M} {l : List B} {i : I}
def visible (keep : I → Prop) (p : All B I) := p.1=[] ∧ keep p.2

lemma visibility (B : Type) {keep : I → Prop} (a : Visible X keep) :
    Visible (matrix X B) (visible keep) := by
  constructor
  · rintro ⟨l,i⟩ t
    change l.length + h i = 0 at t
    exact ⟨List.length_eq_zero_iff.mp (show l.length=0 by omega),a.bottom i (by omega)⟩
  · intro p q e v
    rcases over_iff.mp (moves X p) q e with ⟨t,_⟩|⟨g,w⟩
    · have u := t.length
      rw [v.1,List.length_nil] at u
      omega
    · exact ⟨g.trans v.1,a.edge w v.2⟩
  · rintro ⟨l,i⟩ ⟨w,k⟩ e
    change l=[] at w
    subst l
    change ([] : List B).length + h i = 1 at e
    rw [List.length_nil,zero_add] at e
    rw [←aug_value]
    change aug D _ (row X (([]:List B),i)) = _
    rw [row]
    dsimp only [List.length_nil,faces_nil]
    rw [map_zero,AddMonoidHom.zero_apply,zero_add,Refinement.sign_zero,Cut.line,
      aug_place,aug_value]
    exact a.aug i k e

end HaefligerThurston.Sheets
