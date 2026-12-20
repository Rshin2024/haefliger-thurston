import FiniteSlotComponents
import AffinePlotHomologyOne
import ThinPlotDimension

/-!
# One finite slot with only the Euclidean lower hypothesis

The ordinary hypothesis is automatic through degree two in every
finite dimension and through degree three in dimension at least two.
The lower spectator hypothesis on the remaining slots is still used.
-/

noncomputable section
namespace HaefligerThurston.FiniteSlot
open Placement.Linear (Model ordinary ordinary_iff ordinary_two)
open Placement.Linear.Model Assembly Set FreeAbelianGroup

variable {M : Model} {A : Action M} {E J W I : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Finite W] [Finite I] {n p : ℕ} {U : Rooms I E} {D : System A E J}
  {H : J → AddSubgroup (FreeAbelianGroup W)}

lemma ordinary_low_two (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : Basis.AcyclicBelow (ordinary E).complex 2 := by
  intro i hi h
  obtain rfl : i = 1 := by omega
  exact (ordinary_iff E 0).mp (AffinePlot.homology_one E)

lemma ordinary_low_three (h : 2 ≤ Module.finrank ℝ E) :
    Basis.AcyclicBelow (ordinary E).complex 3 := by
  intro i hi hn
  by_cases he : i < 2
  · exact ordinary_low_two E i hi he
  obtain rfl : i = 2 := by omega
  exact (ordinary_iff E 1).mp (ordinary_two E h)

namespace System

theorem from_ordinary (u : D.Allows U.total)
    (tail : ∀ i, 0 < i → i < n → D.tail.Fills i)
    (low : Basis.AcyclicBelow (ordinary E).complex p)
    (hn : n ≤ p) (choice : n < p ∨ ∃ j, H j = ⊤) :
    Subsingleton ((D.full H U.total).C.H n) :=
  one_slot u tail (fun V _ _ => V.low low) hn choice

theorem one (u : D.Allows U.total) (H : J → AddSubgroup (FreeAbelianGroup W)) :
    Subsingleton ((D.full H U.total).C.H 1) :=
  from_ordinary u (fun i hi h => by omega) (ordinary_low_two E) (by norm_num) (.inl (by norm_num))

theorem two (u : D.Allows U.total) (H : J → AddSubgroup (FreeAbelianGroup W))
    (hd : 2 ≤ Module.finrank ℝ E) (tail : D.tail.Fills 1) :
    Subsingleton ((D.full H U.total).C.H 2) := by
  apply from_ordinary u _ (ordinary_low_three hd) (by norm_num) (.inl (by norm_num))
  intro i hi h
  obtain rfl : i = 1 := by omega
  exact tail

theorem selected_three (u : D.Allows U.total) (hd : 2 ≤ Module.finrank ℝ E)
    (tail : ∀ i, 0 < i → i < 3 → D.tail.Fills i) (j : J) (e : H j = ⊤) :
    Subsingleton ((D.full H U.total).C.H 3) :=
  from_ordinary u tail (ordinary_low_three hd) le_rfl (.inr ⟨j,e⟩)

end System
end HaefligerThurston.FiniteSlot
