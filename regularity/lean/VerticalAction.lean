import VerticalOperator

/-! The same parameter operators on arbitrary one-vertex plot
models, with unrestricted affine degeneracies. -/
noncomputable section
namespace HaefligerThurston.Vertical
open Refinement Refinement.Tuples
open Placement.Linear
open scoped Classical
variable {X Y V : Type} {n m k : ℕ}

open Model
variable {M N : Model} {x : M.obj n} {z : M.A} {r : ℕ}

namespace Operator
variable (T : Operator r) (M : Model)

def act : M.A →+ M.A :=
  Model.extend fun n x => Model.simplex x (T.op _ (AffinePlot.Stairs.ordered n))

lemma gen_op {M : Model} (x : M.obj n) :
    T.act M (gen x) = Model.simplex x (T.op _ (AffinePlot.Stairs.ordered n)) :=
  Model.extend_gen _ _

lemma on_simplex {M : Model} (x : M.obj n) (a : Raw (Fin (n+1))) :
    T.act M (Model.simplex x a) = Model.simplex x (T.op _ a) := by
  refine by_words ((T.act M).comp (Model.simplex x)) ((Model.simplex x).comp (T.op _)) a ?_ ?_
  · rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,Model.simplex,draw_empty,map_zero]
    symm
    apply AddMonoidHom.mem_ker.mp
    apply map_of_span (f:=AddMonoidHom.id _) _ (T.nil (Fin (n+1)))
    rintro _ ⟨v,h,rfl⟩
    apply AddMonoidHom.mem_ker.mpr
    rw [AddMonoidHom.id_apply,List.length_eq_zero_iff.mp h,draw_empty]
  intro m v
  rw [AddMonoidHom.comp_apply,Model.simplex_vector,gen_op,←Model.simplex_map,T.natural,
    AddMonoidHom.comp_apply,AffinePlot.Stairs.ordered,reindex_word,List.map_ofFn,Function.comp_id]

lemma natural_map {M : Model} (f : Model.Map M N) (x : M.A) :
    f.linear (T.act M x) = T.act N (f.linear x) := by
  apply on_gen (f:=f.linear.comp (T.act M)) (g:=(T.act N).comp f.linear)
  intro n x
  rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,gen_op,Map.linear_gen,gen_op]
  generalize T.op (Fin (n+1)) (AffinePlot.Stairs.ordered n) = v
  refine by_words (f.linear.comp (Model.simplex x)) (Model.simplex (f.f x)) v ?_ ?_
  · rw [AddMonoidHom.comp_apply,Model.simplex,Model.simplex,draw_empty,draw_empty,map_zero]
  intro m a
  rw [AddMonoidHom.comp_apply,Model.simplex_vector,Model.simplex_vector,Map.linear_gen,f.pull]

lemma in_degree {M : Model} (x : M.obj n) :
    T.act M (gen x) ∈ M.block (n+r) := by
  rw [gen_op,Model.simplex]
  exact draw_span _ (fun _ => gen_mem _) (T.shift (vector_grade _))

end Operator
end HaefligerThurston.Vertical
