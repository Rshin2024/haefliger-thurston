import SheetDouble

/-! Ordered sheet lists may repeat an index. Insertion uses an
operator on the vertical coefficient, independent of the list. -/
noncomputable section
namespace HaefligerThurston.Sheets
open Wall Paths Cut Refinement Refinement.Tuples Finsupp
variable {I B A M : Type} [Ring A] [AddCommGroup M] {D : DGA A}
    {L : Shape D} {h : I → ℕ} {n k m c : ℕ}
    {W : Left L M} {X : Matrix L h} {lev : I → ℕ}
    {v : Col B I M} {l : List B} {i : I}

abbrev Slice (B I M : Type) [AddCommGroup M] := I → B → M →+ M

namespace Slice
variable (T : Slice B I M)

def place (b : B) : Col B I M →+ Col B I M :=
  liftAddHom (fun p => (singleAddHom (b::p.1,p.2)).comp (T p.2 b))

lemma place_one (b : B) (l : List B) (i : I) (z : M) :
    T.place b (single (l,i) z) = single (b::l,i) (T i b z) :=
  liftAddHom_apply_single _ _ _

lemma point (b : B) (l : List B) (i : I) (z : M) :
    horizontal B I M (T.place b (single (l,i) z)) +
      T.place b (horizontal B I M (single (l,i) z)) = single (l,i) (T i b z) := by
  have e := face_rule l (single i z) (T.place b)
    ((tensor (single i (T i b z))).comp (prepend b)) (by
      intro v _
      rw [line_one,place_one,AddMonoidHom.comp_apply,prepend_word,tensor_word,line_one])
  rw [place_one,horiz_one,horiz_one,e,AddMonoidHom.comp_apply,faces_cons,map_sub,cross_word,
    AddMonoidHom.sub_apply,line_one]
  exact sub_add_cancel _ _

variable [Fintype B]
def cone := ∑ b, T.place b

lemma cone_val (z : Col B I M) : T.cone z = ∑ b, T.place b z :=
  map_sum (AddMonoidHom.eval z) _ _

lemma cone_one (l : List B) (i : I) (z : M) :
    T.cone (single (l,i) z) = ∑ b, single (b::l,i) (T i b z) := by
  simp only [cone_val,place_one]

lemma leading (l : List B) (i : I) (z : M) :
    horizontal B I M (T.cone (single (l,i) z)) +
      T.cone (horizontal B I M (single (l,i) z)) = single (l,i) (∑ b, T i b z) := by
  have e : single (l,i) (∑ b, T i b z) = ∑ b, single (l,i) (T i b z) :=
    map_sum (singleAddHom _) _ _
  rw [cone_val,cone_val,map_sum,←Finset.sum_add_distrib,e]
  exact Finset.sum_congr rfl fun b _ => T.point b l i z

end Slice
end HaefligerThurston.Sheets
