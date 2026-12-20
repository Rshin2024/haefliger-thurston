import CutDivision

/-! Moving the two parts of the homotopy through alternating cut deletion. -/
noncomputable section
namespace HaefligerThurston.Cut
open Wall Paths Refinement Refinement.Tuples Finsupp Telescope
variable {I B A M N : Type} [Ring A] [AddCommGroup M] [AddCommGroup N]
    {D : DGA A} {L : Shape D} {h : I → ℕ} {n m k r : ℕ}
    {X : Matrix L h} {W : Left L M} {l : List B} {i : I}

variable [Fintype B]
namespace Division
variable (P : Division W B) (X : Matrix L h)

lemma liftH_face (h : I → ℕ) (l : List B) (i : I) (z : M) :
    P.liftH h (cross (faces l) (single i z)) =
      -cross (faces l) (single i (sign _ (l.length+h i) (P.H z))) := by
  apply face_rule l _ _ (-tensor (single i (sign _ (l.length+h i) (P.H z))))
  intro t e
  rw [line_one,liftH_one,AddMonoidHom.neg_apply,tensor_word,line_one,
    ←e.length,Nat.succ_add,sign_succ,single_neg,neg_neg]

lemma insert_face (b : B) (l : List B) (i : I) (z : M) :
    P.insert I b (cross (faces l) (single i z)) =
      cross (prepend b (faces l)) (single i (P.S b z)) := by
  apply face_rule l _ _ ((tensor (single i (P.S b z))).comp (prepend b))
  intro t _
  rw [line_one,insert_one,AddMonoidHom.comp_apply,prepend_word,tensor_word,line_one]

lemma run_liftH (l : List B) (i : I) (z : M) :
    run W X B (P.liftH h (single (l,i) z)) +
      P.liftH h (run W X B (single (l,i) z)) =
    single (l,i) (W.d (P.H z) + P.H (W.d z)) +
    line l (sign _ l.length (W.attach (X.row i) (sign _ (l.length+h i) (P.H z)))) +
    P.liftH h (line l (sign _ l.length (W.attach (X.row i) z))) := by
  rw [liftH_one,run_single,run_single,map_add (P.liftH h),map_add (P.liftH h),liftH_face,
    liftH_one,sign_natural _ W.d,sign_twice,sign_natural _ P.H,sign_twice,single_add]
  abel

lemma run_insert (b : B) (l : List B) (i : I) (z : M) :
    run W X B (P.insert I b (single (l,i) z)) +
      P.insert I b (run W X B (single (l,i) z)) =
    single (l,i) (P.S b z) +
    single (b::l,i) (sign _ ((b::l).length+h i) (W.d (P.S b z))) +
    line (b::l) (sign _ (b::l).length (W.attach (X.row i) (P.S b z))) +
    single (b::l,i) (P.S b (sign _ (l.length+h i) (W.d z))) +
    P.insert I b (line l (sign _ l.length (W.attach (X.row i) z))) := by
  rw [insert_one,run_single,run_single,map_add (P.insert I b),map_add (P.insert I b),
    insert_face,insert_one,faces_cons,map_sub,cross_word,AddMonoidHom.sub_apply,line_one]
  abel

end Division
end HaefligerThurston.Cut
