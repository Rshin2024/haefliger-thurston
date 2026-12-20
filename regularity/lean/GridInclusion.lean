import GridPrismWidth

/-! An additive retraction onto families with genuine group values
at every parameter. Its behavior is needed only on such families. -/
noncomputable section
namespace HaefligerThurston.Diagram.Grid
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open HaefligerThurston.AffinePlot.Stairs
variable {X Y V Ω : Type} {n m k : ℕ}
variable {G A : Type} [Group G] [Monoid A] {π : G →* A}


def inclusion (π : G →* A) : Morph (model G) π :=
  ⟨MonoidHom.id G,π,fun _ => rfl⟩

lemma faithful (e : Function.Injective π) {F H : Family (model G) X}
    (a : (inclusion π).send F = (inclusion π).send H) : F=H := by
  apply Family.ext
  · exact congrArg (fun z : Family π X => z.vertex) a
  · funext t
    exact e (congrArg (fun z => z.value t) a)

lemma move_send (F : Family (model G) X) (g : G) :
    (inclusion π).send (F.move g) = ((inclusion π).send F).move g := by
  apply Family.ext
  · rfl
  · exact funext fun _ => map_mul π _ _

lemma move_back (F : Family π X) (g : G) : (F.move g).move g⁻¹ = F := by
  apply Family.ext
  · exact funext fun _ => mul_inv_cancel_right _ _
  · funext t
    change F.value t * π g * π g⁻¹ = _
    rw [mul_assoc,←map_mul,mul_inv_cancel,map_one,mul_one]

open scoped Classical

def take (F : Family π (Fin n)) : Orbit (model G) :=
  if w : ∃ Y, (inclusion π).send Y = F then Diagram.trace w.choose (simplex (whole n)) else 0

lemma take_real (e : Function.Injective π) (F : Family (model G) (Fin n)) :
    take ((inclusion π).send F) = Diagram.trace F (simplex (whole n)) := by
  have w : ∃ Y, (inclusion π).send Y = (inclusion π).send F := ⟨F,rfl⟩
  rw [take,dite_eq_left w,faithful e w.choose_spec]

lemma take_move (e : Function.Injective π) (F : Family π (Fin n)) (g : G) :
    take (F.move g) = take F := by
  by_cases h : ∃ Y, (inclusion π).send Y = F
  · obtain ⟨Y,rfl⟩ := h
    rw [←move_send,take_real e,take_real e,trace_move]
  have a : ¬∃ Y, (inclusion π).send Y = F.move g := by
    rintro ⟨Y,b⟩
    exact h ⟨Y.move g⁻¹,by rw [move_send,b,move_back]⟩
  rw [take,take,dite_eq_right a,dite_eq_right h]

def select (F : Family π X) : Raw X →+ Orbit (model G) :=
  FreeAbelianGroup.lift (fun l => take (label F l).2)

lemma select_word (F : Family π X) (l : List X) :
    select F (word l) = take (label F l).2 := FreeAbelianGroup.lift_apply_of _ _

lemma select_real (e : Function.Injective π) (F : Family (model G) X) (z : Raw X) :
    select ((inclusion π).send F) z = Diagram.trace F (q X z) := by
  induction z using FreeAbelianGroup.induction_on with
  | zero => simp
  | neg _ ih => simp only [map_neg,ih]
  | add _ _ ih ik => simp only [map_add,ih,ik]
  | of l =>
    change select _ (word l) = Diagram.trace _ (simplex l)
    rw [select_word]
    change take ((inclusion π).send (F.pull l.get)) = _
    rw [take_real e,trace_pull,induced_simplex,label_whole]

end HaefligerThurston.Diagram.Grid
