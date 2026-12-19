import FiniteSlotFaces

/-!
# A linear projection to the compact-mark kernel inside a support
-/

noncomputable section
namespace HaefligerThurston.FiniteSlot.Test
open Placement.Linear (Model)
open Placement.Linear.Model Refinement Set
open ThinArray.Slit (pairs)

variable {M : Model} {A : Action M} {n m : ℕ} {z : M.A}
  (T : Test A) (F : Faces M)

def witness (x y : M.obj n) := y ∈ F.label n ∧ T.same x y

def normal (n : ℕ) := byDegree (M:=M) (n:=n) (fun x => chooseGen (T.witness F x))

def projectKer (n : ℕ) := AddMonoidHom.id M.A - T.normal F n

lemma normal_vanishes (h : z ∈ T.ker n) : T.normal F n z = 0 := by
  apply eq_of_span (f:=T.normal F n) (g:=0) _ h
  rintro _ ⟨x,y,hxy,rfl⟩
  have et : T.witness F x = T.witness F y := by
    ext u
    exact and_congr_right fun _ =>
      ⟨fun hu => (T.equiv _).trans ((T.equiv _).symm hxy) hu,
        fun hu => (T.equiv _).trans hxy hu⟩
  rw [map_sub,normal,byDegree_gen,byDegree_gen,et,sub_self,AddMonoidHom.zero_apply]

lemma projectKer_id (h : z ∈ T.ker n) : T.projectKer F n z = z := by
  rw [projectKer,AddMonoidHom.sub_apply,AddMonoidHom.id_apply,T.normal_vanishes F h,sub_zero]

lemma projectKer_into (h : z ∈ F.space n) : T.projectKer F n z ∈ T.ker n ⊓ F.space n := by
  classical
  apply map_of_span _ h
  rintro _ ⟨x,hx,rfl⟩
  have he : ∃ y, T.witness F x y := ⟨x,hx,(T.equiv _).refl _⟩
  rw [projectKer,AddMonoidHom.sub_apply,AddMonoidHom.id_apply,normal,byDegree_gen,chooseGen,
    dite_eq_left he]
  exact ⟨pair_gen (R:=T.same) he.choose_spec.2,
    (F.space n).sub_mem (F.gen_space hx) (F.gen_space he.choose_spec.1)⟩

lemma ker_zero (h : z ∈ T.ker 0) : z = 0 := by
  have k := T.ker_grade h
  rwa [grade_zero,AddSubgroup.mem_bot] at k

end HaefligerThurston.FiniteSlot.Test
