import PathsThinSplit
import ReceiptValue
import AffinePlotHomologyOne

/-!
# Simultaneous induction inputs from strictly lower degrees

The strip, orthogonal and all-coordinate comparisons use only the
same lower-degree assertions in the current total dimension.
-/

noncomputable section
namespace HaefligerThurston.Paths.Array
open ThinArray AffinePlot Filter Set
open Placement.Linear Placement.Linear.Model
open scoped Classical

variable {I J D P : Type} {a : Weight I} {b : Weight J} {n p : ℕ}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
open Module Smooth Fourier
open ThinArray.Internal.Comparison (Trivial)

def Ordinary (n : ℕ) : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E],
    n≤finrank ℝ E → Subsingleton ((ordinary E).complex.H n)

structure Prior (n : ℕ) : Prop where
  usual : ∀ k, 0<k → k<n → Ordinary k
  arrays : ∀ k, 0<k → k<n → Range k

lemma first : Ordinary 1 := by
  intro E _ _ _ _
  exact (ordinary_iff E 0).mp (AffinePlot.homology_one E)

lemma simultaneous_first : Range 1 := by
  intro D P _ _ _ _ _ _ _ _ U a
  exact (family_iff a D P 0).mp (ThinArray.homology_one _ _ _)

theorem start : Prior 2 := by
  constructor
  · intro k u v;rw [show k=1 by omega];exact first
  intro k u v;rw [show k=1 by omega];exact simultaneous_first

namespace Prior
variable (w : Prior n)
include w

theorem acyclic (d : n≤finrank ℝ D) : Assembly.Basis.AcyclicBelow (ordinary D).complex n :=
  fun k hk hd => w.usual k hk hd D (hd.le.trans d)

theorem thin [Nontrivial D] (d : n≤finrank ℝ (D×P)) (a : Weight I) :
    Lower a D P n := range_lower w.arrays a d

theorem below (d : n≤finrank ℝ (ℝ×P)) : Placement.Linear.Below P n :=
  fun _ a => w.thin d a

theorem area (d : n≤finrank ℝ (ℝ×P)) : ThinArray.Slit.Family.Low I P n :=
  fun a => w.thin (D:=ℝ×P) (P:=Trivial)
    (d.trans_eq (ThinArray.Internal.Comparison.remove (ℝ×P)).toLinearEquiv.finrank_eq.symm) a

variable {ι F : Type} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

theorem receipt (e : Space ι ≃L[ℝ] ℝ × F) (d : n≤Fintype.card ι) (U : Type) :
    Receipt.Prior ι U F n := by
  have h : n≤finrank ℝ (Space ι) := by rw [finrank_euclideanSpace];exact d
  have b := h.trans_eq e.toLinearEquiv.finrank_eq
  exact ⟨w.acyclic h,fun i => w.area (h.trans_eq (Slot.Boxes.decompose i).toLinearEquiv.finrank_eq),
    w.thin b,w.area b⟩

theorem extend (ho : Ordinary n) (hs : Range n) : Prior (n+1) := by
  constructor
  · intro k a b
    rcases (Nat.le_of_lt_succ b).eq_or_lt with rfl|h
    · exact ho
    exact w.usual _ a h
  intro k a b
  rcases (Nat.le_of_lt_succ b).eq_or_lt with rfl|h
  · exact hs
  exact w.arrays _ a h

end Prior
end HaefligerThurston.Paths.Array
