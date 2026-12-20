import FiniteDirect.AffinePlotStairHom
import FiniteDirect.AffinePlotChains

/-!
# Ordered tuples on finite ordinals and raw list chains

One linear operator reads words of a fixed length. The augmented
list boundary becomes alternating deletion in the usual ordering.
-/

noncomputable section
namespace FiniteOrderTools.AffinePlot.Stairs
open Refinement Refinement.Tuples

variable {X Y A B : Type} [AddCommGroup A] [AddCommGroup B] {m n : ℕ}

lemma vector_of_length (l : List X) (h : l.length = n) :
    ∃ v : Fin n → X, List.ofFn v = l := by
  subst n
  exact ⟨l.get,List.ofFn_get l⟩

def render (F : (Fin n → X) → A) : Raw X →+ A :=
  FreeAbelianGroup.lift (fun l => if h : l.length = n then
    F (fun i => l.get (Fin.cast h.symm i)) else 0)

lemma render_vector (F : (Fin n → X) → A) (v : Fin n → X) :
    render F (word (List.ofFn v)) = F v := by
  rw [render,word,FreeAbelianGroup.lift_apply_of,dite_eq_left List.length_ofFn]
  simp only [List.get_ofFn,Fin.cast_cast,Fin.cast_refl,id_eq]

lemma render_zero (F : (Fin n → X) → A) {l : List X} (h : l.length ≠ n) :
    render F (word l) = 0 := by
  rw [render,word,FreeAbelianGroup.lift_apply_of,dite_eq_right h]

lemma render_map (f : X → Y) (F : (Fin n → Y) → A) (z : Raw X) :
    render F (reindex f z) = render (fun v => F (f ∘ v)) z := by
  induction z using FreeAbelianGroup.induction_on with
  | zero => simp
  | neg _ ih => simp only [map_neg,ih]
  | add _ _ ih ik => simp only [map_add,ih,ik]
  | of l =>
    change render F (reindex f (word l)) = render _ (word l)
    rw [reindex_word]
    by_cases h : l.length = n
    · obtain ⟨v,rfl⟩ := vector_of_length l h
      rw [List.map_ofFn,render_vector,render_vector]
    · rw [render_zero _ (by rwa [List.length_map]),render_zero _ h]

lemma vector_faces (v : Fin (n+1) → X) :
    faces (List.ofFn v) = ∑ i : Fin (n+1), (-1:ℤ)^i.val •
      word (List.ofFn (fun j => v (i.succAbove j))) := by
  induction n with
  | zero =>
    rw [List.ofFn_succ,faces_cons,Fin.sum_univ_one]
    simp
  | succ n ih =>
    rw [List.ofFn_succ,faces_cons,Fin.sum_univ_succ,ih,Fin.val_zero,pow_zero,one_smul,
      Fin.succAbove_zero,map_sum,sub_eq_add_neg,← Finset.sum_neg_distrib]
    rw [add_right_inj]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_zsmul,prepend_word,Fin.val_succ,pow_succ,mul_neg_one,neg_smul,
      List.ofFn_succ (f:=fun j => v (i.succ.succAbove j)),Fin.succ_succAbove_zero]
    simp only [Fin.succ_succAbove_succ]

lemma render_boundary (F : (Fin (n+1) → X) → A) (G : (Fin n → X) → B) (D : A →+ B)
    (h : ∀ v, D (F v) = ∑ i : Fin (n+1), (-1:ℤ)^i.val • G (fun j => v (i.succAbove j)))
    (z : Raw X) : D (render F z) = render G (boundary _ z) := by
  induction z using FreeAbelianGroup.induction_on with
  | zero => simp
  | neg _ ih => simp only [map_neg,ih]
  | add _ _ ih ik => simp only [map_add,ih,ik]
  | of l =>
    change D (render F (word l)) = render G (boundary _ (word l))
    rw [boundary_word]
    by_cases hl : l.length = n+1
    · obtain ⟨v,rfl⟩ := vector_of_length l hl
      rw [render_vector,h,vector_faces,map_sum]
      simp only [map_zsmul,render_vector]
    · rw [render_zero _ hl,map_zero]
      symm
      apply AddMonoidHom.mem_ker.mp
      have le : words (Face l) ≤ (render G).ker := by
        apply (AddSubgroup.closure_le _).mpr
        rintro _ ⟨u,hu,rfl⟩
        exact AddMonoidHom.mem_ker.mpr (render_zero _ (by have := hu.length; omega))
      exact le (faces_words _)

def standard (n : ℕ) := word (List.ofFn (corner : Fin (n+1) → Point n))

lemma standard_length (n : ℕ) : standard n ∈ lengthAtMost n (n+1) :=
  word_mem (by rw [List.length_ofFn] : (List.ofFn (corner : Fin (n+1) → Point n)).length ≤ n+1)

lemma standard_boundary (n : ℕ) :
    boundary _ (standard (n+1)) = ∑ i : Fin (n+2), (-1:ℤ)^i.val •
      reindex (bary (facePoints i)) (standard n) := by
  rw [standard,boundary_word,vector_faces]
  apply Finset.sum_congr rfl
  intro i _
  rw [standard,reindex_word,List.map_ofFn]
  simp only [Function.comp_def,bary_corner]
  rfl

end FiniteOrderTools.AffinePlot.Stairs
