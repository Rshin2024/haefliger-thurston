import BridgePinGrade

/-! Per-atom estimates need only be proved for terms surviving
normalization, with no loss in the original occurrence count. -/
noncomputable section
namespace HaefligerThurston.Wall.Tuples.Bridge
open Finsupp hiding some
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open Tensor
variable {G I J V : Type} [AddCommGroup V] {n m k r : ℕ}
open scoped Classical

variable {x y : Col I G} {t : Pin I G}


def pure (P : Col I G → Prop) := ∀ x, P x → ∃ i l, x = single i (simplex l)

lemma term_at {P : Col I G → Prop} (e : pure P) (v : Terms P n x)
    (u : t ∈ (pack x).support) : P (atomOf t) := by
  have h : x ∈ full (fun t => P (atomOf t)) := by
    apply v.mem
    intro y a
    obtain ⟨i,l,rfl⟩ := e y a
    exact full_single (fun _ => a)
  exact full_mem h u

theorem active_map {P : Col I G → Prop} {Q : V → Prop} (e : pure P) (v : Terms P n x)
    (f : Col I G →+ V)
    (h : ∀ t ∈ (pack x).support, P (atomOf t) → Terms Q m (f (atomOf t))) :
    Terms Q (n*m) (f x) := by
  let g := fun t => if t ∈ (pack x).support then f (atomOf t) else 0
  have a : f x = onPins g x := by
    apply pin_eq
    intro t p
    rw [on_atom,show g t = _ from ite_eq_left p]
  rw [a]
  apply v.map
  intro y p
  obtain ⟨i,l,rfl⟩ := e y p
  by_cases c : Clear l
  · let t : Pin I G := (i,⟨l,c⟩)
    change Terms _ _ (onPins g (atomOf t))
    rw [on_atom]
    by_cases d : t ∈ (pack x).support
    · rw [show g t = _ from ite_eq_left d]
      exact h _ d p
    · rw [show g t = _ from ite_eq_right d]
      exact Terms.empty
  · rw [removed_zero c,single_zero,map_zero];exact Terms.empty

lemma recognized {i : I} {l : List G} (e : atomOf t = single i (simplex l)) :
    t.1=i ∧ t.2.val=l :=
  pin_single (by rw [←e,pack_atom,support_single _ one_ne_zero,Finset.mem_singleton])

end HaefligerThurston.Wall.Tuples.Bridge
