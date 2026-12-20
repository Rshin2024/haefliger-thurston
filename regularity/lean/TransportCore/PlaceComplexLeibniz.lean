import TransportCore.PlaceComplexCross

/-!
# Leibniz rule and grading of the mixed shuffle
-/

noncomputable section
namespace FiniteOrderTools.Placement.Linear.Pairing
open Refinement FreeAbelianGroup Model

variable {M N L : Model} {n m : ℕ} (F : Pairing M N L)

lemma shuffle_realize (x : M.obj n) (y : N.obj m) (u : List (Fin (n+1))) (v : List (Fin (m+1))) :
    F.paired x y (Tuples.shuffle u v) = F.cross (simplex x (Tuples.word u))
      (simplex y (Tuples.word v)) := by
  cases u with
  | nil => rw [Tuples.shuffle_nil,map_zero,simplex,draw_empty,map_zero,AddMonoidHom.zero_apply]
  | cons i is =>
    cases v with
    | nil => rw [Tuples.shuffle_nil',map_zero,show simplex y (Tuples.word []) = 0 from draw_empty _,map_zero]
    | cons j js =>
      obtain ⟨f,hf⟩ := AffinePlot.Stairs.vector_of_length (i::is) (List.length_cons ..)
      obtain ⟨g,hg⟩ := AffinePlot.Stairs.vector_of_length (j::js) (List.length_cons ..)
      rw [← hf,← hg,simplex_vector,simplex_vector,F.cross_gen,← F.paired_map,
        Tuples.reindex_shuffle,ord,ord,List.map_ofFn,List.map_ofFn,Function.comp_id,Function.comp_id]

lemma on_left (x : M.obj n) (y : N.obj m) (z : Tuples.Raw (Fin (n+1))) :
    F.paired x y (Tuples.left (ord m) z) = F.cross (simplex x z) (gen y) := by
  induction z using FreeAbelianGroup.induction_on with
  | zero => simp
  | neg _ ih => simp only [map_neg,AddMonoidHom.neg_apply,ih]
  | add _ _ ih ik => simp only [map_add,AddMonoidHom.add_apply,ih,ik]
  | of l =>
    change F.paired x y (Tuples.left _ (Tuples.word l)) = _
    rw [Tuples.left_word,F.shuffle_realize,ord,simplex_vector,N.identity]

lemma on_right (x : M.obj n) (y : N.obj m) (z : Tuples.Raw (Fin (m+1))) :
    F.paired x y (Tuples.rightFactor (ord n) z) = F.cross (gen x) (simplex y z) := by
  induction z using FreeAbelianGroup.induction_on with
  | zero => simp
  | neg _ ih => simp only [map_neg,ih]
  | add _ _ ih ik => simp only [map_add,ih,ik]
  | of l =>
    change F.paired x y (Tuples.rightFactor _ (Tuples.word l)) = _
    rw [Tuples.rightFactor_word,F.shuffle_realize,ord,simplex_vector,M.identity]

lemma paired_exception (x : M.obj n) (y : N.obj m) (u : List (Fin (n+1))) (v : List (Fin (m+1))) :
    F.paired x y (Tuples.exceptional u v) = 0 := by
  cases u <;> cases v <;> simp only [Tuples.exceptional,map_zero]
  rename_i i is j js
  cases is <;> cases js <;> simp only [Tuples.terminal,map_zero]
  exact draw_empty _

lemma derivative (x : M.obj n) : simplex x (Tuples.faces (ord n)) = M.d (gen x) := by
  rw [← simplex_id x,simplex_d,AffinePlot.Stairs.ordered,Tuples.boundary_word]
  rfl

theorem leibniz_gen (x : M.obj n) (y : N.obj m) :
    L.d (F.cross (gen x) (gen y)) =
      F.cross (M.d (gen x)) (gen y) + sign _ n (F.cross (gen x) (N.d (gen y))) := by
  rw [F.cross_gen,F.paired_d,Tuples.shuffle_boundary,map_add,map_add,sign_natural,F.on_left,
    F.on_right,F.paired_exception,add_zero,ord_length,Nat.add_sub_cancel,derivative,derivative]

theorem leibniz {x : M.A} (h : x ∈ M.block n) {y : N.A} (k : y ∈ N.block m) :
    L.d (F.cross x y) = F.cross (M.d x) y + sign _ n (F.cross x (N.d y)) := by
  induction h using AddSubgroup.closure_induction with
  | zero => simp
  | neg _ _ ih => simp only [map_neg,AddMonoidHom.neg_apply,ih];abel
  | add _ _ _ _ ih ik => simp only [map_add,AddMonoidHom.add_apply,ih,ik];abel
  | mem _ h =>
    obtain ⟨u,rfl⟩ := h
    induction k using AddSubgroup.closure_induction with
    | zero => simp
    | neg _ _ ih => simp only [map_neg,ih];abel
    | add _ _ _ _ ih ik => simp only [map_add,ih,ik];abel
    | mem _ h =>
      obtain ⟨v,rfl⟩ := h
      exact F.leibniz_gen u v

lemma cross_grade_gen (x : M.obj n) (y : N.obj m) :
    F.cross (gen x) (gen y) ∈ L.grade (n+m) := by
  rw [F.cross_gen]
  apply F.paired_grade
  have he : Tuples.words (Tuples.Path (ord n) (ord m)) ≤ level _ (n+m) := by
    apply (AddSubgroup.closure_le _).mpr
    rintro _ ⟨l,hl,rfl⟩
    apply Tuples.word_mem
    have h := hl.length
    rw [ord_length,ord_length] at h
    omega
  exact he (Tuples.shuffle_words _ _)

theorem cross_grade {x : M.A} (h : x ∈ M.block n) {y : N.A} (k : y ∈ N.block m) :
    F.cross x y ∈ L.grade (n+m) := by
  induction h using AddSubgroup.closure_induction with
  | zero => simp
  | neg _ _ ih => rw [map_neg,AddMonoidHom.neg_apply];exact AddSubgroup.neg_mem _ ih
  | add _ _ _ _ ih ik =>
    rw [map_add,AddMonoidHom.add_apply]
    exact AddSubgroup.add_mem _ ih ik
  | mem _ h =>
    obtain ⟨u,rfl⟩ := h
    apply map_of_span _ k
    rintro _ ⟨v,rfl⟩
    exact F.cross_grade_gen u v

end FiniteOrderTools.Placement.Linear.Pairing
