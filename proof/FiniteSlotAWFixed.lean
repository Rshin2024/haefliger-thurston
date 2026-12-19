import FiniteSlotAWFaces

/-!
# Grouping the marked correction by observed second simplex
-/

noncomputable section
namespace HaefligerThurston.FiniteSlot.Product
open Placement.Linear Placement.Linear.Model
open Placement.Linear.Pairing (ord ord_length)
open Relative
open Refinement.Tuples

variable {M N L : Model} {A : Action M} {C : Action N} {J : Type} {n m p : ℕ}
  (F : Product M N L) {P : M.A →+ M.A} {Q : Equations A J} {B : Faces M} {z : L.A}

lemma observe_run (P : M.A →+ M.A) (T : Test A) (R : Test C)
    (x : M.obj p) (a : N.obj p) (u v : List (Fin (p+1))) :
    (F.observe T R).linear (Cut.run (aux F.mix P x a) u v) =
    Cut.run (term P T (R.project.f a)) u v (gen x) := by
  induction v generalizing u with
  | nil => rw [Cut.run,Cut.run,map_zero,AddMonoidHom.zero_apply]
  | cons i v ih =>
    rw [Cut.run,Cut.run,map_add,AddMonoidHom.add_apply,ih,term_apply,front_gen,aux,F.observe_cross,
      project_face]

def fix (P : M.A →+ M.A) : L.A →+ L.A :=
  Model.extend (fun _ x => correction F.mix P (F.first.f x) (F.second.f x))

def diag : L.A →+ L.A :=
  Model.extend (fun n x => F.mix.paired (F.first.f x) (F.second.f x)
    (Diagonal.trace _ (n+1) (AffinePlot.Stairs.ordered n)))

lemma fix_gen (P : M.A →+ M.A) (x : L.obj n) :
    F.fix P (gen x) = correction F.mix P (F.first.f x) (F.second.f x) := extend_gen _ _

lemma diag_gen (x : L.obj n) : F.diag (gen x) =
    F.mix.paired (F.first.f x) (F.second.f x) (Diagonal.trace _ (n+1) (AffinePlot.Stairs.ordered n)) :=
  extend_gen _ _

lemma sweep_eq (P : M.A →+ M.A) (z : L.A) : F.sweep P z = F.fix P z + F.diag z := by
  apply on_gen (g:=F.fix P + F.diag)
  intro n x
  rw [AddMonoidHom.add_apply,F.sweep_gen,trace_eq,F.fix_gen,F.diag_gen]

lemma diag_kernel (T : Test A) (R : Test C) (h : z ∈ F.ker T R n) :
    F.diag z ∈ F.ker T R (n+1) := by
  apply Refinement.map_of_span _ h
  rintro _ ⟨x,y,hxy,rfl⟩
  rw [map_sub,F.diag_gen,F.diag_gen]
  exact F.paired_kernel _ _ hxy

lemma support_first (h : z ∈ F.support B n) : F.first.linear z ∈ B.space n := by
  apply Refinement.map_of_span _ h
  rintro _ ⟨x,hx,rfl⟩
  rw [Map.linear_gen]
  exact B.gen_space hx

lemma project_fixed (P : M.A →+ M.A) (T : Test A) (R : Test C)
    (a : R.quotient.obj p) (h : z ∈ FiniteSlot.span L p
      (fun x => R.project.f (F.second.f x) = a)) :
    (F.observe T R).linear (F.fix P z) = Relative.evaluate P T a (F.first.linear z) := by
  apply Refinement.eq_of_span (f:=(F.observe T R).linear.comp (F.fix P))
    (g:=(Relative.evaluate P T a).comp F.first.linear) _ h
  rintro _ ⟨x,hx,rfl⟩
  rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,F.fix_gen,Map.linear_gen,
    correction,F.observe_run,hx,Relative.evaluate]

lemma project_fix_zero (hp : Q.Primitive B p P) (j : J) (R : Test C)
    (a : R.quotient.obj p) (h : z ∈ FiniteSlot.span L p
      (fun x => R.project.f (F.second.f x) = a)) (hz : z ∈ F.support B p)
    (he : z ∈ F.ker Q.compact (Test.exactly C) p) (hs : z ∈ F.ker (Q.sheet j) R p) :
    (F.observe (Q.sheet j) R).linear (F.fix P z) = 0 := by
  rw [F.project_fixed P _ R a h]
  exact evaluate_zero hp j a (F.support_first hz) (F.ker_first he) (F.ker_first hs)

end HaefligerThurston.FiniteSlot.Product
