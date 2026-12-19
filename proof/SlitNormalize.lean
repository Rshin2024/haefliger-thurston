import SlitPrism

/-!
# A natural integral normalization homotopy on every reduced plot model
-/

noncomputable section
namespace HaefligerThurston.ThinArray.Slit.Normalization
open Refinement Refinement.Tuples Placement.Linear Placement.Linear.Model
open AffinePlot.Stairs (ordered ordered_boundary sectionRaw section_boundary section_natural
  retract retract_nil retract_cons retract_boundary retract_natural delta delta_apply section_grade)

variable {X : Type} {M N : Model} {n m : ℕ}

lemma retract_grade (l : List X) (n : ℕ) (hl : l.length = n) :
    retract X n (word l) ∈ words (fun u => u.length = n+1) := by
  induction n generalizing l with
  | zero =>
    rw [List.length_eq_zero_iff.mp hl,retract_nil]
    exact AddSubgroup.zero_mem _
  | succ n ih =>
    cases l with
    | nil => simp at hl
    | cons x xs =>
      rw [retract_cons]
      apply prepend_words (P:=fun u => u.length = n+1)
        (fun u hu => by rw [List.length_cons,hu])
      rw [delta_apply,boundary_word]
      apply AddSubgroup.sub_mem _ (AddSubgroup.sub_mem _ (section_grade _ _ hl) (word_mem hl))
      apply map_words _ (faces_words _)
      intro y hy
      exact ih y (by have := hy.length;omega)

def read (x : M.obj n) : Raw (Fin (n+1)) →+ M.A :=
  Placement.Linear.draw (fun _ v => red (M.pull x v))

lemma read_d (x : M.obj n) (u : Raw (Fin (n+1))) :
    M.d (read x u) = read x (Tuples.boundary _ u) := by
  apply Placement.Linear.draw_boundary (fun _ v => red (M.pull x v)) M.d _ _ u
  · exact fun _ => d_bottom (M.grade_le _ (red_mem _))
  intro k v
  rw [d_red]
  simp only [M.comp]

lemma read_side (x : M.obj n) (v : Fin (m+1) → Fin (n+1)) (u : Raw (Fin (m+1))) :
    read x (reindex v u) = read (M.pull x v) u := by
  rw [read,read,draw_reindex]
  simp only [M.comp]

lemma read_ordered (x : M.obj n) : read x (ordered n) = red x := by
  rw [read,ordered,draw_vector,M.identity]

lemma read_natural (F : Model.Map M N) (x : M.obj n) (u : Raw (Fin (n+1))) :
    F.linear (read x u) = read (F.f x) u := by
  rw [read,draw_target,read]
  simp only [Model.Map.linear_red,F.pull]

def applyWords (M : Model) (w : ∀ n, Raw (Fin (n+1))) : M.A →+ M.A :=
  Model.extend (fun n x => read x (w n))

lemma words_natural (F : Model.Map M N) (w : ∀ n, Raw (Fin (n+1))) (z : M.A) :
    F.linear (applyWords M w z) = applyWords N w (F.linear z) := by
  apply Model.on_gen (f:=F.linear.comp (applyWords M w)) (g:=(applyWords N w).comp F.linear)
  intro k x
  rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,applyWords,applyWords,Model.extend_gen,
    Model.Map.linear_gen,Model.extend_gen,read_natural]

def normalize (M : Model) := applyWords M (fun n => sectionRaw _ (n+1) (ordered n))

def trace (M : Model) := applyWords M (fun n => retract _ (n+1) (ordered n))

lemma normalize_gen (x : M.obj n) :
    normalize M (gen x) = read x (sectionRaw _ (n+1) (ordered n)) := by
  unfold normalize applyWords
  rw [Model.extend_gen]

lemma trace_gen (x : M.obj n) :
    trace M (gen x) = read x (retract _ (n+1) (ordered n)) := by
  unfold trace applyWords
  rw [Model.extend_gen]

lemma normalize_grade {z : M.A} (hz : z ∈ M.block n) : normalize M z ∈ M.grade n := by
  apply map_of_span _ hz
  rintro _ ⟨x,rfl⟩
  rw [normalize_gen]
  apply draw_span (fun _ v => red (M.pull x v)) (fun _ => red_mem _)
  exact section_grade _ _ List.length_ofFn

lemma trace_grade {z : M.A} (hz : z ∈ M.block n) : trace M z ∈ M.grade (n+1) := by
  apply map_of_span _ hz
  rintro _ ⟨x,rfl⟩
  rw [trace_gen]
  apply draw_span (fun _ v => red (M.pull x v)) (fun _ => red_mem _)
  exact retract_grade _ _ List.length_ofFn

lemma normalize_d {z : M.A} (hz : z ∈ M.block (n+1)) :
    M.d (normalize M z) = normalize M (M.d z) := by
  apply eq_of_span (f:=M.d.comp (normalize M)) (g:=(normalize M).comp M.d) _ hz
  rintro _ ⟨x,rfl⟩
  rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,normalize_gen,read_d,
    section_boundary,ordered_boundary,d_succ]
  simp only [map_sum,map_zsmul,← section_natural,read_side,normalize_gen]

theorem trace_boundary {z : M.A} (hz : z ∈ M.grade (n+1)) :
    M.d (trace M z) + trace M (M.d z) = normalize M z - z := by
  have h : M.d (trace M z) + trace M (M.d z) = normalize M z - clean M z := by
    apply eq_of_span (f:=M.d.comp (trace M) + (trace M).comp M.d) (g:=normalize M - clean M)
      _ (M.grade_le _ hz)
    rintro _ ⟨x,rfl⟩
    have e : Tuples.boundary _ (retract _ (n+2) (ordered (n+1))) =
        delta (n+1) (retract _ (n+1)) (ordered (n+1)) :=
      retract_boundary _ _ List.length_ofFn.le
    rw [AddMonoidHom.add_apply,AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,
      AddMonoidHom.sub_apply,trace_gen,read_d,e,delta_apply,map_sub,map_sub,read_ordered,
      normalize_gen,clean_gen,sub_add_eq_add_sub,sub_eq_iff_eq_add,add_right_inj,d_succ,
      ordered_boundary]
    simp only [map_sum,map_zsmul,← retract_natural,read_side,trace_gen]
  rwa [clean_grade hz] at h

end HaefligerThurston.ThinArray.Slit.Normalization
