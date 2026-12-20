import WallCentralStack

/-! Projection from the induced central module onto base tuples. -/
noncomputable section
namespace HaefligerThurston.Wall.Tuples
open Finsupp HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples Tensor
variable {Z B G I J : Type} [Monoid Z] [Monoid B] [Monoid G]
    {h : I → ℕ} {l : J → ℕ} {n m k p r q : ℕ}

namespace Coords
variable (C : Coords Z B G) {X : Matrix (shape Z) h} {s : Mark X}
    {A : Contraction s} {x : Col I Z} {y : Normal B} {z : Col I G}


variable (s : Mark X)

lemma constant_unit (x : Normal Z) :
    induced (fun _ : Z => (1:B)) x = (ringData Z).e x • (1:Normal B) := by
  change _ = eps Z x • _
  induction x using normal_induction with
  | zero => simp
  | neg _ ih => rw [map_neg,map_neg,ih,neg_smul]
  | add _ _ ih ik => rw [map_add,map_add,ih,ik,add_smul]
  | init z zs =>
    cases zs with
    | nil => rw [induced_simplex,eps_point,one_zsmul];rfl
    | cons w ws =>
      rw [induced_simplex,List.map_cons,List.map_cons,eps_higher,zero_smul]
      exact simplex_degenerate (.repeated ..)

def ontoBase : Col I G →+ Normal B where
  toFun z := induced C.lower (z s.at0)
  map_zero' := by simp
  map_add' a b := by simp

lemma onto_val (z : Col I G) : C.ontoBase s z = induced C.lower (z s.at0) := rfl

lemma onto_right (z : Col I G) (a : Normal G) :
    C.ontoBase s (Wall.act a z) = C.ontoBase s z * induced C.lower a := by
  rw [onto_val,act_coeff,onto_val]
  exact push_product _ (map_mul C.lower) _ _

lemma onto_embed (x : Col I Z) :
    C.ontoBase s (C.embed I x) = s.eps x • (1:Normal B) := by
  rw [onto_val,embed_val,induced_comp,show C.lower ∘ C.inject = fun _ => 1 from
    funext C.lower_inject]
  exact constant_unit _

lemma onto_stack (x : Col I Z) (a : Normal B) :
    C.ontoBase s (C.stack x a) = s.eps x • a := by
  rw [stack_def,onto_right,onto_embed,induced_comp,
    show C.lower ∘ C.origin = id from funext (fun x => C.back (1,x)),induced_id,
    smul_mul_assoc,one_mul]

lemma onto_d (z : Col I G) :
    C.ontoBase s ((C.extendMatrix X).d z) = d B (C.ontoBase s z) := by
  have p : C.ontoBase s (primary (ringData G) h z) = d B (C.ontoBase s z) := by
    rw [onto_val,p_coeff,s.low0,sign_zero,onto_val,induced_chain];rfl
  rw [Matrix.d,total,AddMonoidHom.add_apply,map_add,p]
  suffices a : C.ontoBase s (extend (C.extendMatrix X).row z) = 0 by rw [a,add_zero]
  induction z using Finsupp.induction with
  | zero => simp
  | single_add i y z _ _ ih =>
    rw [map_add,map_add,extend_single,onto_right]
    have v := ih (by rw [onto_val,p_coeff,s.low0,sign_zero,onto_val,induced_chain];rfl)
    rw [v,add_zero]
    change C.ontoBase s (C.embed I (X.row i)) * _ = _
    rw [onto_embed,s.reduced.mp (s.cycles i),zero_smul,zero_mul]

end Coords
end HaefligerThurston.Wall.Tuples
