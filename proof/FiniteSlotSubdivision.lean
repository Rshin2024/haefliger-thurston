import FiniteSlotRead
import AffinePlotTight

/-!
# Standard staircase subdivision with an arbitrary affine model
-/

noncomputable section
namespace HaefligerThurston.FiniteSlot.Action
open Placement.Linear Placement.Linear.Model
open Refinement Refinement.Tuples
open AffinePlot (Point bary corner facePoints)
open AffinePlot.Stairs (standard standard_mesh mesh mesh_narrow standard_steps standard_boundary
  mesh_boundary mesh_affine standard_length hom hom_boundary hom_affine hom_cons hom_zero changed_val)

variable {m n k j : ℕ} {M : Model} (A : Action M)

lemma hom_grade (k : ℕ) (l : List (Point n)) (h : l.length = m) :
    hom n k m (word l) ∈ Placement.Linear.level (Point n) m := by
  induction m generalizing l with
  | zero =>
    rw [hom_zero]
    exact AddSubgroup.zero_mem _
  | succ m ih =>
    cases l with
    | nil => simp at h
    | cons x l =>
      rw [hom_cons]
      apply prepend_words (P:=fun u => u.length = m+1) (fun u hu => by rw [List.length_cons,hu])
      rw [changed_val,boundary_word]
      have e : mesh n k (word (x::l)) ∈ Placement.Linear.level (Point n) m :=
        collect ((mesh_narrow (p:=m) (l:=x::l) ⟨h,standard_steps _⟩ k).enlarge (fun _ v => v.1))
      apply AddSubgroup.sub_mem _ (AddSubgroup.sub_mem _ e (word_mem h))
      apply map_words _ (faces_words _)
      intro y hy
      exact ih y (by have := hy.length;omega)

lemma mesh_grade (n k : ℕ) : mesh n k (standard n) ∈ Placement.Linear.level (Point n) n :=
  collect ((standard_mesh n k).enlarge (fun _ h => h.1))

def render (x : M.obj n) : Raw (Point n) →+ M.A :=
  draw (fun _ v => gen (A.sample x v))

lemma render_vector (x : M.obj n) (v : Fin (m+1) → Point n) :
    A.render x (word (List.ofFn v)) = gen (A.sample x v) := draw_vector _ _

lemma render_standard (x : M.obj n) : A.render x (standard n) = gen x := by
  rw [standard,render_vector,A.identity]

lemma render_d (x : M.obj n) (z : Raw (Point n)) :
    M.d (A.render x z) = A.render x (boundary _ z) := by
  apply draw_boundary (fun _ v => gen (A.sample x v)) M.d (fun _ => d_vertex _) _ z
  intro m v
  simp only [d_succ,A.pull]

lemma render_face (x : M.obj n) (f : Fin (m+1) → Fin (n+1)) (z : Raw (Point m)) :
    A.render x (reindex (bary (AffinePlot.corner ∘ f)) z) = A.render (M.pull x f) z := by
  rw [render,render,draw_reindex]
  simp only [A.change,Function.comp_def]

def subdivision (k : ℕ) : M.A →+ M.A :=
  Model.extend (fun n x => A.render x (mesh n k (standard n)))

def prism (k : ℕ) : M.A →+ M.A :=
  Model.extend (fun n x => A.render x (hom n k (n+1) (standard n)))

lemma subdivision_gen (x : M.obj n) (k : ℕ) :
    A.subdivision k (gen x) = A.render x (mesh n k (standard n)) := extend_gen _ _

lemma prism_gen (x : M.obj n) (k : ℕ) :
    A.prism k (gen x) = A.render x (hom n k (n+1) (standard n)) := extend_gen _ _

lemma subdivision_block {z : M.A} (hz : z ∈ M.block n) (k : ℕ) :
    A.subdivision k z ∈ M.block n := by
  apply map_of_span _ hz
  rintro _ ⟨x,rfl⟩
  rw [subdivision_gen]
  exact draw_span _ (fun _ => gen_mem _) (mesh_grade _ _)

lemma prism_block {z : M.A} (hz : z ∈ M.block n) (k : ℕ) :
    A.prism k z ∈ M.block (n+1) := by
  apply map_of_span _ hz
  rintro _ ⟨x,rfl⟩
  rw [prism_gen]
  exact draw_span _ (fun _ => gen_mem _) (hom_grade _ _ List.length_ofFn)

lemma subdivision_d {z : M.A} (hz : z ∈ M.block (n+1)) (k : ℕ) :
    M.d (A.subdivision k z) = A.subdivision k (M.d z) := by
  apply eq_of_span (f:=M.d.comp (A.subdivision k)) (g:=(A.subdivision k).comp M.d) _ hz
  rintro _ ⟨x,rfl⟩
  rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,subdivision_gen,render_d,mesh_boundary,
    standard_boundary,d_succ,map_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul,map_zsmul,map_zsmul,← mesh_affine,subdivision_gen]
  exact congrArg (fun z => (-1:ℤ)^i.val • z) (A.render_face x i.succAbove _)

lemma prism_boundary {z : M.A} (hz : z ∈ M.block (n+1)) (k : ℕ) :
    M.d (A.prism k z) + A.prism k (M.d z) = A.subdivision k z - z := by
  apply eq_of_span (f:=M.d.comp (A.prism k) + (A.prism k).comp M.d)
    (g:=A.subdivision k - AddMonoidHom.id M.A) _ hz
  rintro _ ⟨x,rfl⟩
  have e := congrArg (A.render x) (hom_boundary k (n+1) (standard_length (n+1)))
  rw [map_add,map_sub,render_standard] at e
  rw [AddMonoidHom.add_apply,AddMonoidHom.sub_apply,AddMonoidHom.comp_apply,
    AddMonoidHom.comp_apply,AddMonoidHom.id_apply,prism_gen,render_d,subdivision_gen,← e,
    add_right_inj,d_succ,standard_boundary,map_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul,map_zsmul,map_zsmul,← hom_affine,prism_gen]
  exact congrArg (fun z => (-1:ℤ)^i.val • z) (A.render_face x i.succAbove _).symm

end HaefligerThurston.FiniteSlot.Action
