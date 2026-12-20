import BridgePick

/-! The relation joining a surviving tuple to its own boundary terms,
and a simultaneous reference for all cancellations. -/
noncomputable section
namespace HaefligerThurston.Wall.Tuples.Bridge
open Finsupp hiding some
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open Tensor
variable {G I J V : Type} [AddCommGroup V] {n m k r : ℕ}
open scoped Classical

variable {x y : Col I G} {t : Pin I G}


def first (t : Pin I G) := t.2.val.head t.2.property.1

def link (D : Col I G →+ Col I G) (x : Col I G) (t v : Pin I G) :=
  t ∈ (pack x).support ∧ v ∈ (pack (D (atomOf t))).support

def site (D : Col I G →+ Col I G) (x : Col I G) (t : Pin I G) :=
  Walk.pick (link D x) ↑(pack x).support t

def anchor (D : Col I G →+ Col I G) (x : Col I G) (t : Pin I G) :=
  first (site D x t)

lemma agree (D : Col I G →+ Col I G) (h : t ∈ (pack x).support) {s : Pin I G}
    (e : s ∈ (pack (D (atomOf t))).support) :
    anchor D x t = anchor D x s :=
  congrArg first (Walk.pick_eq ↑(pack x).support (R:=link D x) ⟨1,.next (.inl ⟨h,e⟩) (.nil _)⟩)

lemma support_width {P : Col I G → Prop} (h : Terms P n x)
    (v : ∀ x, P x → ∃ i l, x = single i (simplex l)) : (pack x).support.card ≤ n := by
  induction h with
  | zero => simp
  | single p =>
    obtain ⟨i,l,rfl⟩ := v _ p
    by_cases e : Clear l
    · change (pack (atomOf (i,⟨l,e⟩))).support.card ≤ _
      rw [pack_atom,support_single _ one_ne_zero,Finset.card_singleton]
    · simp [removed_zero e]
  | neg _ ih => rw [map_neg,support_neg];exact ih
  | add _ _ ih ik =>
    exact (Finset.card_le_card (pin_union _ _)).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add ih ik))
  | enlarge _ e ih => exact ih.trans e

theorem nearby (D : Col I G →+ Col I G) (u : Pin I G) (e : u ∈ (pack x).support) :
    site D x u ∈ (pack x).support ∧
    ∃ n ≤ 2*(pack x).support.card, Walk (link D x) u (site D x u) n := by
  have w := Walk.in_part (link D x) (S:=↑(pack x).support) e
  exact ⟨w.1,Walk.short w.2 (fun _ _ a => a.1)⟩

end HaefligerThurston.Wall.Tuples.Bridge
