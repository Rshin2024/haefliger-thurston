import CutWindow

/-! Each edge deletes one cut or is an edge of the old matrix.
The two cases give inherited support and incidence conditions. -/
noncomputable section
namespace HaefligerThurston.Cut
open Wall Paths Refinement Refinement.Tuples Finsupp Telescope
variable {I B A M N : Type} [Ring A] [AddCommGroup M] [AddCommGroup N]
    {D : DGA A} {L : Shape D} {h : I → ℕ} {n m k r : ℕ}
    {X : Matrix L h} {W : Left L M} {l : List B} {i : I}

variable {lev : I → ℕ} {c : ℕ}

def Moves (X : Matrix L h) (p q : All B I) :=
  (Face p.1 q.1 ∧ q.2=p.2) ∨ (q.1=p.1 ∧ q.2 ∈ (X.row p.2).support)

lemma moves (X : Matrix L h) (p : All B I) :
    row X p ∈ over A (Moves X p) := by
  apply AddSubgroup.add_mem
  · apply face_mem
    intro t u
    rw [line_one]
    apply over_one
    exact Or.inl ⟨u,rfl⟩
  · rw [sign_natural]
    apply sign_mem
    apply each_mem
    intro j e
    rw [line_one]
    apply over_one
    exact Or.inr ⟨rfl,e⟩

lemma step {p q : Index B I} (a : q ∈ ((resolved X B).row p).support) :
    Moves X (embed p) (embed q) := by
  apply over_iff.mp (moves _ _) _
  apply mem_remove.mp
  change q ∈ (-remove (row X (embed p))).support at a
  rwa [support_neg] at a

lemma inherits {keep : I → Prop} (v : Visible X keep) {p q : Index B I}
    (a : q ∈ ((resolved X B).row p).support) (e : keep p.2) : keep q.2 := by
  rcases step a with ⟨_,g⟩|⟨_,g⟩
  · exact (show q.2=p.2 from g).symm ▸ e
  · exact v.edge g e

lemma includes {p q : Index B I} (a : q ∈ ((resolved X B).row p).support) :
    (embed q).1 ⊆ (embed p).1 := by
  rcases step a with ⟨f,_⟩|⟨f,_⟩
  · exact fun _ h => f.mem h
  · rw [f];exact List.Subset.refl _

lemma single_row (X : Matrix L h) (b : B) (i : I) :
    (resolved X B).row ((b,[]),i) = place (Prod.mk (b,[])) (X.row i) := by
  change -remove (cross (faces [b]) (single i 1) +
    line [b] (sign _ 1 (X.row i))) = _
  rw [faces_cons,faces_nil,map_zero,sub_zero,cross_word,map_add,remove_line,zero_add,
    sign_succ,Refinement.sign_zero,map_neg,map_neg,neg_neg]
  apply each_eq (remove.comp (line [b])) (place (Prod.mk (b,[])))
  intro j _
  rw [AddMonoidHom.comp_apply,line_one,remove_cons,place_one]

lemma double_row (X : Matrix L h) (b t : B) (i : I) (e : h i=0) :
    (resolved X B).row ((b,[t]),i) = single ((b,[]),i) 1 - single ((t,[]),i) 1 := by
  change -remove (cross (faces [b,t]) (single i 1) +
    line [b,t] (sign _ 2 (X.row i))) = _
  rw [Left.row_zero X i e,map_zero,map_zero,add_zero,faces_cons,faces_cons,faces_nil,map_zero,
    sub_zero,prepend_word,map_sub,cross_word,cross_word,AddMonoidHom.sub_apply,
    line_one,line_one,map_sub,remove_cons,remove_cons,neg_sub]

end HaefligerThurston.Cut
