import VerticalPairs

/-! The two identities hold in the entire integral ambient group,
before imposing any regularity or incidence hypotheses. -/
noncomputable section
namespace HaefligerThurston.Vertical
open Refinement Refinement.Tuples
open Placement.Linear
open scoped Classical
variable {X Y V : Type} {n m k : ℕ}

open Model
variable {M N : Model} {x : M.obj n} {z : M.A} {r : ℕ}


def project (M : Model) := norm.act M
def cylinder (M : Model) := hom.act M

lemma project_simplex (x : M.obj n) (v : Raw (Fin (n+1))) :
    project M (Model.simplex x v) = Model.simplex x (projection _ v) :=
  norm.on_simplex x v

lemma cylinder_simplex (x : M.obj n) (v : Raw (Fin (n+1))) :
    cylinder M (Model.simplex x v) = Model.simplex x (prism _ v) :=
  hom.on_simplex x v

theorem idem (M : Model) (z : M.A) : project M (project M z) = project M z := by
  apply on_gen (f:=(project M).comp (project M)) (g:=project M)
  intro n x
  rw [AddMonoidHom.comp_apply,←simplex_id x,project_simplex,project_simplex,projection_idem]

theorem commute (M : Model) (z : M.A) : M.d (project M z) = project M (M.d z) := by
  apply on_gen (f:=M.d.comp (project M)) (g:=(project M).comp M.d)
  intro n x
  rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,←simplex_id x,project_simplex,
    simplex_d,simplex_d,project_simplex,projection_boundary]

theorem homology (M : Model) (z : M.A) :
    M.d (cylinder M z) + cylinder M (M.d z) = z - project M z := by
  refine on_gen (f:=M.d.comp (cylinder M) + (cylinder M).comp M.d)
    (g:=AddMonoidHom.id M.A - project M) z ?_
  intro n x
  rw [AddMonoidHom.add_apply,AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,
    AddMonoidHom.sub_apply,AddMonoidHom.id_apply,←simplex_id x,cylinder_simplex,simplex_d,
    simplex_d,cylinder_simplex,←map_add,homotopy,map_sub,project_simplex]

lemma erases {v : Raw (Fin (n+1))} (e : v ∈ degenerateChains _)
    (x : M.obj n) : project M (Model.simplex x v) = 0 := by
  rw [project_simplex,projection,Diagram.Grid.zero_group e,map_zero]

lemma hom_eq (M : Model) (z : M.A) : M.d z=0 →
    M.d (cylinder M z) = z-project M z := by
  intro h
  have t := homology M z
  rw [h,map_zero,add_zero] at t
  exact t

end HaefligerThurston.Vertical
