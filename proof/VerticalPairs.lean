import VerticalAction

/-! Naturality for differences, arbitrary support tests closed under
pulling back a simplex, and the reduced chain complex. -/
noncomputable section
namespace HaefligerThurston.Vertical
open Refinement Refinement.Tuples
open Placement.Linear
open scoped Classical
variable {X Y V : Type} {n m k : ℕ}

open Model
variable {M N : Model} {x : M.obj n} {z : M.A} {r : ℕ}

namespace Operator
variable (T : Operator r)

lemma difference {x y : M.obj n} {S : AddSubgroup M.A}
    (e : ∀ v : Fin (n+r+1) → Fin (n+1),
      gen (M.pull x v) - gen (M.pull y v) ∈ S) :
    T.act M (gen x - gen y) ∈ S := by
  rw [map_sub,T.gen_op,T.gen_op]
  refine map_words (f:=Model.simplex x - Model.simplex y) ?_ (T.shift (vector_grade id))
  intro l hl
  obtain ⟨v,rfl⟩ := AffinePlot.Stairs.vector_of_length l hl
  rw [AddMonoidHom.sub_apply,simplex_vector,simplex_vector]
  exact e v

lemma reduced {x : M.obj n} {S : AddSubgroup M.A}
    (e : ∀ v : Fin (n+r+1) → Fin (n+1), red (M.pull x v) ∈ S) :
    T.act M (red x) ∈ S := by
  apply T.difference
  intro v
  rw [M.base_pull]
  exact e v

lemma grade (e : z ∈ M.grade n) : T.act M z ∈ M.grade (n+r) := by
  apply map_of_span _ e
  rintro _ ⟨x,rfl⟩
  exact T.reduced fun _ => red_mem _

lemma block (e : z ∈ M.block n) : T.act M z ∈ M.block (n+r) := by
  apply map_of_span _ e
  rintro _ ⟨x,rfl⟩
  exact T.in_degree _

def baseMap (M : Model) : Model.Map M M where
  f {_} _ := M.base _
  based _ := rfl
  pull _ _ := (M.base_pull _).symm

lemma clean_val (M : Model) (z : M.A) :
    M.clean z = z - (baseMap M).linear z := by
  refine on_gen (f:=M.clean) (g:=AddMonoidHom.id _ - (baseMap M).linear) z ?_
  intro n x
  rw [AddMonoidHom.sub_apply,AddMonoidHom.id_apply,Map.linear_gen,clean_gen]
  rfl

lemma clean (M : Model) (z : M.A) : M.clean (T.act M z) = T.act M (M.clean z) := by
  rw [clean_val,clean_val,map_sub,T.natural_map]

end Operator
end HaefligerThurston.Vertical
