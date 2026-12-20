import FiniteSlotReadGap

/-!
# Vanishing in one finite-exception kernel

All spectator equations are allowed below the induction degree.
In that degree one sheet tested on all columns suffices. The inputs
are the ordinary lower vanishing for the inner regions and simultaneous
fillings in the other slots in strictly smaller positive degrees.
-/

noncomputable section
namespace HaefligerThurston.FiniteSlot.System
open Placement.Linear (Model)
open Placement.Linear.Model Refinement FreeAbelianGroup Assembly

variable {M : Model} {A : Action M} {E J W I : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Finite W] {n p : ℕ} {U : Set E} {D : System A E J}
  {H : J → AddSubgroup (FreeAbelianGroup W)} (F : Exterior U)

theorem at_position (hu : IsOpen U) (he : ∀ j, U ⊆ D.sheet j)
    (tail : ∀ i, 0 < i → i < n → D.tail.Fills i)
    (low : Basis.AcyclicBelow (innerRegion U).model.complex p)
    (hn : n ≤ p) (choice : n < p ∨ ∃ j, H j = ⊤) :
    Subsingleton ((D.position H F.toSector U).C.H n) := by
  apply ((D.position H F.toSector U).C.vanishes n).mpr
  intro z hz
  cases n with
  | zero =>
    rw [columns_zero _ _ z ((D.position H F.toSector U).small _ hz.1)]
    exact AddSubgroup.zero_mem _
  | succ n =>
    have hx := D.read_split H F hu he hz.1
    unfold split at hx
    have hd := D.read_cycle H F hz
    rcases choice with hl | ⟨j,hj⟩
    · obtain ⟨v,hv,ev⟩ := hx.below hd tail low hl
      exact D.write_boundary H F hu he hz.1 hv ev
    obtain ⟨v,hv,ev⟩ := hx.selected hd tail (fun i e f => low i e (f.trans_le hn)) j hj
    exact D.write_boundary H F hu he hz.1 hv ev

variable [Finite I] {V : Rooms I E}

def Low (V : Rooms I E) (p : ℕ) :=
  ∀ X : Rooms I E, X.enclosed V → IsCompact (closure X.total) →
    Basis.AcyclicBelow (innerRegion X.total).model.complex p

theorem one_slot (h : D.Allows V.total)
    (tail : ∀ i, 0 < i → i < n → D.tail.Fills i)
    (low : Low V p) (hn : n ≤ p) (choice : n < p ∨ ∃ j, H j = ⊤) :
    Subsingleton ((D.full H V.total).C.H n) := by
  apply from_products h _ le_rfl
  intro X e hx F k hk
  exact at_position F X.open_total
    (h.mono (subset_closure.trans e.total)).2
    (fun i hi he => tail _ hi (he.trans_le hk))
    (low X e hx) (hk.trans hn) (choice.imp_left (fun u => hk.trans_lt u))

theorem spectator (h : D.Allows V.total) (H : J → AddSubgroup (FreeAbelianGroup W))
    (tail : ∀ i, 0 < i → i < n → D.tail.Fills i)
    (low : Low V p) (hn : n < p) :
    Subsingleton ((D.full H V.total).C.H n) :=
  one_slot h tail low hn.le (.inl hn)

theorem selected (h : D.Allows V.total)
    (tail : ∀ i, 0 < i → i < p → D.tail.Fills i)
    (low : Low V p) (j : J) (e : H j = ⊤) :
    Subsingleton ((D.full H V.total).C.H p) :=
  one_slot h tail low le_rfl (.inr ⟨j,e⟩)

end HaefligerThurston.FiniteSlot.System
