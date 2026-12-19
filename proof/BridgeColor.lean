import BridgeContact

/-! One additive operator per input chain. The center is constant
on the boundary terms of each active atom. -/
noncomputable section
namespace HaefligerThurston.Wall.Tuples.Bridge
open Finsupp hiding some
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open Tensor
variable {G I J V : Type} [AddCommGroup V] {n m k r : ℕ}
open scoped Classical

variable {x y : Col I G} {t : Pin I G}


def color (c : Pin I G → G) (H : G → Col I G →+ V) : Col I G →+ V :=
  onPins fun t => H (c t) (atomOf t)

lemma color_val (c : Pin I G → G) (H : G → Col I G →+ V) (t : Pin I G) :
    color c H (atomOf t) = H (c t) (atomOf t) := on_atom _ _

lemma color_adjacent (D : Col I G →+ Col I G) (H : G → Col I G →+ V)
    (e : t ∈ (pack x).support) :
    color (anchor D x) H (D (atomOf t)) =
      H (anchor D x t) (D (atomOf t)) := by
  apply pin_eq
  intro y p
  rw [color_val,agree D e p]

theorem local_identity (D : Col I G →+ Col I G) (H : G → Col I G →+ Col I G)
    (e : ∀ g v, D (H g v) + H g (D v) = v) (x : Col I G) :
    D (color (anchor D x) H x) + color (anchor D x) H (D x) = x := by
  let K := color (anchor D x) H
  apply pin_eq (f:=D.comp K + K.comp D) (g:=AddMonoidHom.id _)
  intro t p
  rw [AddMonoidHom.add_apply,AddMonoidHom.comp_apply,AddMonoidHom.comp_apply]
  unfold K
  rw [color_val,color_adjacent D H p]
  exact e _ _

lemma color_map {P : AddSubgroup V} (c : Pin I G → G) (H : G → Col I G →+ V)
    (e : ∀ t ∈ (pack x).support, ∀ u, H u (atomOf t) ∈ P) :
    color c H x ∈ P := by
  apply pin_mem
  intro t p
  rw [color_val]
  exact e _ p _

lemma first_entry (t : Pin I G) : first t ∈ t.2.val := List.head_mem _

end HaefligerThurston.Wall.Tuples.Bridge
