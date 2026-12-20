import GridIdentity

/-! The same signed list, applied to both members of a marked pair.
No estimate deduced by subtracting two independent lists is used. -/
noncomputable section
namespace HaefligerThurston.Diagram.Grid
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open HaefligerThurston.AffinePlot.Stairs
variable {X Y V Ω : Type} {n m k : ℕ}
variable {G A : Type} [Group G] [Monoid A] {π : G →* A}

open Wall
def mark (π : G →* A) (F H : Family (model G) X) :=
  Diagram.trace ((inclusion π).send F) - Diagram.trace ((inclusion π).send H)

lemma good (F H : Family (model G) X) (z : Normal X) : mark π F H z ∈ genuine π := by
  refine ⟨Diagram.trace F z - Diagram.trace H z,?_⟩
  rw [map_sub,Morph.pass_trace,Morph.pass_trace];rfl

lemma change_mark (F H : Family (model G) X) (z : Normal X) (r : Rule Ω)
    (E : Evaluation Ω G) (e : Function.Injective π) :
    (inclusion π).pass (r.operate E (retrieve e (mark π F H z))) =
      mark π (E.substitute F) (E.substitute H) (q _ (r.op X (raw X z))) := by
  rw [mark,AddMonoidHom.sub_apply,map_sub,retrieve_trace,retrieve_trace,map_sub,
    Rule.on_trace,Rule.on_trace,map_sub,Morph.pass_trace,Morph.pass_trace]
  rfl

def image (E : Evaluation Ω G) (π : G →* A) (F H : Family (model G) X)
    (P : List (Parameter Ω X) → Prop) (z : Orbit π) :=
  ∃ l, P l ∧ z = mark π (E.substitute F) (E.substitute H) (simplex l)

lemma image_built (E : Evaluation Ω G) (F H : Family (model G) X)
    {P : List (Parameter Ω X) → Prop} {x : Raw (Parameter Ω X)} (u : Built word P m x) :
    Terms (image E π F H P) m (mark π (E.substitute F) (E.substitute H) (q _ x)) :=
  counted u ((mark π (E.substitute F) (E.substitute H)).comp (q _))
    (fun l h => ⟨l,h,rfl⟩)

variable {B : Type} [Fintype B] [Nonempty B]
namespace Selectors
variable (s : Selectors Ω B) (E : Evaluation Ω G) (e : Function.Injective π)

theorem slice_pair (b i : B) (F H : Family (model G) X) {l : List X}
    (t : l.length = n+1) (c : n < Fintype.card B) :
    Terms (image E π F H (s.portion i n)) (2^n * width B n)
      (s.slice E e b i (mark π F H (simplex l))) := by
  rw [slice_eq _ _ _ _ _ (good _ _ _),push,AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,
    change_mark]
  exact image_built _ _ _ (s.controlled_piece i c t)

theorem track_pair (F H : Family (model G) X) {l : List X} (t : l.length = n+1) :
    Terms (image E π F H (valid s.weights (n+2))) (2^n * cost B (n+1))
      (s.track E e (mark π F H (simplex l))) := by
  rw [track,AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,change_mark]
  exact image_built _ _ _ (s.controlled_prism t)

end Selectors
end HaefligerThurston.Diagram.Grid
