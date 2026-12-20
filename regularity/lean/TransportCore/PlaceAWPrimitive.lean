import TransportCore.PlaceAWCut

/-!
# Filling the mixed Alexander–Whitney terms

For a split with a positive-dimensional second face, the first face
has degree below the degree of the input cycle. At the terminal split
the second face is the basepoint and the mixed operation vanishes.
-/

noncomputable section
namespace FiniteOrderTools.Placement.Linear.Pairing
open Refinement FreeAbelianGroup Model
open AffinePlot.Stairs (vector_of_length cuts)

variable {M N L : Model} {n p m : ℕ} (F : Pairing M N L)

def assisted (x : M.obj n) (y : N.obj n) : Cut.Pair (Fin (n+1)) L.A := fun u v =>
  F.cross (M.primitive (simplex x (Tuples.word u))) (simplex y (Tuples.word v))

def direct (x : M.obj n) (y : N.obj n) : Cut.Pair (Fin (n+1)) L.A := fun u v =>
  F.cross (simplex x (Tuples.word u)) (simplex y (Tuples.word v))

lemma assisted_left (x : M.obj n) (y : N.obj n) (v : List (Fin (n+1))) (z) :
    Cut.fst (F.assisted x y) v z =
      F.cross (M.primitive (simplex x z)) (simplex y (Tuples.word v)) := by
  induction z using FreeAbelianGroup.induction_on with
  | zero => simp
  | neg _ ih => simp only [map_neg,AddMonoidHom.neg_apply,ih]
  | add _ _ ih ik => simp only [map_add,AddMonoidHom.add_apply,ih,ik]
  | of l => exact Cut.fst_word _ _ _

lemma assisted_right (x : M.obj n) (y : N.obj n) (u : List (Fin (n+1))) (z) :
    Cut.snd (F.assisted x y) u z =
      F.cross (M.primitive (simplex x (Tuples.word u))) (simplex y z) := by
  induction z using FreeAbelianGroup.induction_on with
  | zero => simp
  | neg _ ih => simp only [map_neg,ih]
  | add _ _ ih ik => simp only [map_add,ih,ik]
  | of l => exact Cut.snd_word _ _ _

lemma assisted_delta (x : M.obj n) (y : N.obj n) (u v : List (Fin (n+1))) :
    Cut.delta (F.assisted x y) u v =
      F.cross (M.primitive (M.d (simplex x (Tuples.word u)))) (simplex y (Tuples.word v)) +
      sign _ (u.length-1) (F.cross (M.primitive (simplex x (Tuples.word u)))
        (N.d (simplex y (Tuples.word v)))) := by
  rw [Cut.delta,F.assisted_left,F.assisted_right,simplex_d,simplex_d,
    Tuples.boundary_word,Tuples.boundary_word]

lemma simple_block (x : M.obj n) (l : List (Fin (n+1))) (hl : l.length = m+1) :
    simplex x (Tuples.word l) ∈ M.block m := by
  obtain ⟨v,rfl⟩ := vector_of_length l hl
  rw [simplex_vector]
  exact gen_mem _

lemma assisted_d (low : Assembly.Basis.AcyclicBelow M.complex p)
    (x : M.obj p) (y : N.obj p) (s : List (Fin (p+1))) (i : Fin (p+1)) (t : List (Fin (p+1)))
    (e : p = s.length + t.length) :
    L.d (F.assisted x y (s++[i]) (i::t)) + Cut.delta (F.assisted x y) (s++[i]) (i::t) =
      F.direct x y (s++[i]) (i::t) := by
  rw [F.assisted_delta,assisted,direct,List.length_append,List.length_singleton,Nat.add_sub_cancel]
  have hx := simple_block x (s++[i]) (by rw [List.length_append,List.length_singleton])
  have hy := simple_block y (i::t) (List.length_cons ..)
  by_cases h : s.length < p
  · have hg := M.grade_le _ (primitive_mem hx)
    rw [F.leibniz hg hy,sign_succ]
    have he := primitive_eq low h hx
    have hk := congrArg (fun a => F.cross a (simplex y (Tuples.word (i::t)))) he
    simp only [map_add,AddMonoidHom.add_apply,F.cross_clean] at hk
    rw [← hk]
    abel
  · have ht : t = [] := List.length_eq_zero_iff.mp (by omega)
    subst t
    have hz : simplex y (Tuples.word [i]) = gen (N.base 0) := by
      have he : [i] = List.ofFn (fun _ : Fin 1 => i) := by
        rw [List.ofFn_succ,List.ofFn_zero]
      rw [he,simplex_vector]
      exact congrArg gen (N.vertex _)
    rw [hz,d_vertex,F.cross_right,F.cross_right,F.cross_right,map_zero,map_zero,map_zero,
      add_zero,add_zero]

lemma direct_run (x : M.obj n) (y : N.obj n) (u l : List (Fin (n+1))) :
    Cut.run (F.direct x y) u l = F.paired x y (cuts u l) := by
  induction l generalizing u with
  | nil => simp [Cut.run,cuts]
  | cons i l ih =>
    rw [Cut.run,cuts,map_add,F.shuffle_realize,ih]
    rfl

def correct (x : M.obj n) (y : N.obj n) := Cut.run (F.assisted x y) [] (ord n)

lemma correct_grade (x : M.obj n) (y : N.obj n) : F.correct x y ∈ L.grade (n+1) := by
  apply Cut.run_mem
  intro s i t e
  have h : n+1 = s.length + (t.length+1) := by
    simpa only [List.nil_append,ord_length,List.length_append,List.length_cons] using
      congrArg List.length e
  have hx := simple_block x (s++[i]) (by rw [List.length_append,List.length_singleton])
  have hy := simple_block y (i::t) (List.length_cons ..)
  have hc := F.cross_grade (M.grade_le _ (primitive_mem hx)) hy
  rw [show s.length+1+t.length = n+1 by omega] at hc
  exact hc

theorem correct_boundary (low : Assembly.Basis.AcyclicBelow M.complex p)
    (x : M.obj p) (y : N.obj p) :
    L.d (F.correct x y) + Cut.back (F.assisted x y) [] (Tuples.faces (ord p)) =
      F.paired x y (cuts [] (ord p)) := by
  have h (u) : F.assisted x y u [] = 0 := by rw [assisted,show simplex y (Tuples.word []) = 0
    from draw_empty _,map_zero]
  have k (u) : F.assisted x y [] u = 0 := by
    rw [assisted,show simplex x (Tuples.word []) = 0 from draw_empty _,map_zero,map_zero,
      AddMonoidHom.zero_apply]
  rw [correct,← Cut.split_boundary _ h k,← F.direct_run]
  apply Cut.compare
  intro s i t e
  apply F.assisted_d low
  have he := congrArg List.length e
  simp only [List.nil_append,ord_length,List.length_append,List.length_cons] at he
  omega

end FiniteOrderTools.Placement.Linear.Pairing
