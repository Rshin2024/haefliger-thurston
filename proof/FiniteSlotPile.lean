import FiniteSlotRetain
import FiniteSlotMerge

/-!
# Distributivity for ordered finite sums of gap complexes

The projection for the last gap is applied separately in each degree.
The equality is one of chain subgroups before passing to homology.
-/

noncomputable section
namespace HaefligerThurston.FiniteSlot
open Assembly
open Placement.Linear (Model)
open Placement.Linear.Model Refinement Set
open FreeAbelianGroup

variable {M : Model} {A : Action M} {E J W I : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n m i p : ℕ} {K : Set E} {P : Sector (slotAction E)}
  {U : Rooms I E} {z : Col W (slots E M)}

lemma columns_zero (M : Model) (W : Type) (z : Col W M)
    (h : z ∈ (columns W M).chain 0) : z = 0 := by
  apply AddMonoidHom.ext
  intro w
  have e : z w ∈ M.grade 0 := h w
  rwa [grade_zero,AddSubgroup.mem_bot] at e

namespace System

variable (D : System A E J) (H : J → AddSubgroup (FreeAbelianGroup W)) (T : Nest U K)

def pile (P : Sector (slotAction E)) : ℕ → Domain (columns W (slots E M))
  | 0 => D.position H P (T.center 0).total
  | m+1 => merger (pile P m) (D.position H P (T.center (m+1)).total)

lemma into_pile (P : Sector (slotAction E)) (e : i ≤ m) (n : ℕ) :
    (D.position H P (T.center i).total).fit n ≤ (D.pile H T P m).fit n := by
  induction m with
  | zero => rw [Nat.eq_zero_of_le_zero e,pile]
  | succ m ih =>
    rw [pile]
    rcases Nat.eq_or_lt_of_le e with rfl|h
    · exact le_sup_right
    exact (ih (Nat.le_of_lt_succ h)).trans le_sup_left

lemma pile_map {V : Type} [AddCommGroup V] (P : Sector (slotAction E))
    {S : AddSubgroup V} (f : Col W (slots E M) →+ V)
    (g : ∀ i ≤ m, ∀ z ∈ (D.position H P (T.center i).total).fit n, f z ∈ S)
    (hz : z ∈ (D.pile H T P m).fit n) : f z ∈ S := by
  induction m generalizing z with
  | zero => exact g 0 le_rfl _ hz
  | succ m ih =>
    rw [pile] at hz
    obtain ⟨x,hx,y,hy,rfl⟩ := AddSubgroup.mem_sup.mp
      (show z ∈ (D.pile H T P m).fit n ⊔ (D.position H P (T.center (m+1)).total).fit n from hz)
    rw [map_add]
    exact S.add_mem (ih (fun i h => g i (Nat.le_succ_of_le h)) hx) (g _ le_rfl _ hy)

lemma pile_le (P : Sector (slotAction E)) {S : AddSubgroup (Col W (slots E M))}
    (g : ∀ i ≤ m, (D.position H P (T.center i).total).fit n ≤ S) :
    (D.pile H T P m).fit n ≤ S :=
  fun _ hz => D.pile_map H T P (AddMonoidHom.id _) (fun i h _ hx => g i h hx) hz

variable [Finite I]

theorem distributive (h : D.Allows U.total) (P : Sector (slotAction E)) (m n : ℕ) :
    (D.pile H T P m).fit n ⊓ (D.position H P (T.center (m+1)).total).fit n =
      (D.pile H T (impose P (withGap (T.center (m+1)).total)) m).fit n := by
  have inc (i : ℕ) (hi : i ≤ m) : closure (T.center i).total ⊆ (T.center (m+1)).total :=
    T.inc (by omega : 4*i+2 < 4*(m+1)+2)
  have e (j) : (T.center (m+1)).total ⊆ D.sheet j :=
    subset_closure.trans ((T.contained _).trans (h.2 j))
  apply le_antisymm
  · intro z hz
    rw [← D.retain_self H hz.2]
    exact D.pile_map H T P (applyTo (retain M (T.center (m+1)).total n))
      (fun i hi _ hx => D.into_pile H T _ hi _
        (D.retain_position H (T.compact _) (inc i hi) e hx)) hz.1
  apply D.pile_le H T
  intro i hi
  exact le_inf ((D.to_inner H _ _ _ _).trans (D.into_pile H T _ hi _))
    (D.to_outer H (subset_closure.trans (inc i hi)) _ _)

end System
end HaefligerThurston.FiniteSlot
