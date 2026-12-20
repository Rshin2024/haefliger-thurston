import GridRule

/-! Every natural operation on graphs yields an operation on the
normalized quotient by constant right translations. -/
noncomputable section
namespace HaefligerThurston.Diagram.Grid
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open HaefligerThurston.AffinePlot.Stairs
variable {X Y V Ω : Type} {n m k : ℕ}
variable {G : Type} [Group G] (E : Evaluation Ω G)
    (a : List (Weight Ω))

namespace Rule
variable (r : Rule Ω)

def simple (F : Family (model G) X) :=
  (Diagram.trace (E.substitute F)).comp ((q _).comp (r.op X))

lemma simple_val (F : Family (model G) X) (z : Raw X) :
    r.simple E F z = Diagram.trace (E.substitute F) (q _ (r.op X z)) := rfl

lemma simple_empty (F : Family (model G) X) : r.simple E F (word []) = 0 := by
  rw [simple_val,r.empty,map_zero]

def recipe : Recipe (model G) (Orbit (model G)) where
  run F := (r.simple E F).comp (raw _)
  nat F f z := by
    rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,simple_val,simple_val,
      E.pull,trace_pull,induced_q,r.natural,raw_maps]

lemma apply_draw (F : Family (model G) X) (z : Normal X) :
    (r.recipe E).map (draw F z) = r.simple E F (raw X z) := (r.recipe E).on_draw _ _

lemma right (g : G) (x : Chains (model G)) :
    (r.recipe E).map (x * vertex (model G) g) = (r.recipe E).map x := by
  induction x using Diagram.induction with
  | zero => rw [zero_mul]
  | neg _ ih => simp only [neg_mul,map_neg,ih]
  | add _ _ ih ik => simp only [add_mul,map_add,ih,ik]
  | init n F =>
    rw [move_draw,apply_draw,apply_draw,simple_val,simple_val,E.equivariant,trace_move]

def operate : Orbit (model G) →+ Orbit (model G) := descend (r.recipe E).map (r.right E)

lemma on_trace (F : Family (model G) X) (z : Normal X) :
    r.operate E (Diagram.trace F z) =
      Diagram.trace (E.substitute F) (q _ (r.op X (raw X z))) :=
  r.apply_draw E F z

lemma on_face (F : Family (model G) X) (z : Normal X) :
    r.operate E (face _ (Diagram.trace F z)) =
      Diagram.trace (E.substitute F) (q _ (r.op X (boundary X (raw X z)))) := by
  rw [face_trace]
  exact (r.apply_draw E _ _).trans (commute (r.simple E F) (r.simple_empty E F) _)

end Rule

theorem operation_homotopy (F : Family (model G) X) (z : Normal X) :
    face _ ((straight a).operate E (Diagram.trace F z)) +
      (straight a).operate E (face _ (Diagram.trace F z)) =
    Diagram.trace F z - (top a).operate E (Diagram.trace F z) := by
  rw [Rule.on_trace,Rule.on_face,Rule.on_trace,face_trace,d_q,←map_add,←map_add]
  change Diagram.trace _ (q _ (boundary _ (prism a X _) + prism a X _)) = _
  rw [homotopy,map_sub,map_sub,←induced_q,←trace_pull,E.fixed,restored]
  rfl

theorem orbit_homotopy (z : Orbit (model G)) :
    face _ ((straight a).operate E z) + (straight a).operate E (face _ z) =
      z - (top a).operate E z := by
  obtain ⟨t,rfl⟩ := onto _ z
  induction t using Diagram.induction with
  | zero => simp only [map_zero,add_zero,sub_zero]
  | neg _ ih => simp only [map_neg,←neg_add,ih,neg_sub,neg_sub_neg]
  | add _ _ ih ik =>
    simp only [map_add]
    rw [add_add_add_comm,ih,ik,sub_add_sub_comm]
  | init n F => exact operation_homotopy E a F _

end HaefligerThurston.Diagram.Grid
