import FullSlotOccurrences
import SheetProjection

/-!
# Retained-color equations on the genuine diagram imply the pairing hypotheses

Use the canonical signed unnormalized section and its exact
compatibility with color restriction.
-/

noncomputable section
namespace HaefligerThurston.Fourier.Vertical.Stage
open Filter Real Smooth AffinePlot
open scoped Classical Topology ContDiff RealInnerProductSpace
open ThinArray ThinArray.Slit Slot Slot.Boxes Assembly
open Graph Graph.Color
open FiniteSlot.Occurrences
open Refinement.Tuples FreeAbelianGroup

variable {ι I U : Type} [Fintype ι] {n m b : ℕ}
  {X : Stage ι I} {K : I → Slot.Chart ι X.N b}
  {s : I → ℝ} {A : ℕ → ℝ} {L : List ι} {z : Sheets.Bundle ι}

def keepAt (o : Option X.selectedAxis) :=
  Source.keep (ι:=ι) (Subtype.val : {c // retains o c} → Set ι)

def represented (n : ℕ) (p : Sheets.Paint ι n) : Color.Source ι (Set ι) := ⟨n,p⟩

lemma keepAt_eq (o : Option X.selectedAxis) (p q : Sheets.Paint ι n)
    (h : keepAt o (represented n p) = keepAt o (represented n q)) :
    observationAt o p = observationAt o q := by
  have e : Color.restrict p (Subtype.val : {c // retains o c} → Set ι) =
      Color.restrict q (Subtype.val : {c // retains o c} → Set ι) :=
    eq_of_heq (Sigma.mk.inj h).2
  exact congrArg (fun f => fun c => normalizeAt (plots f c)) e

lemma kept_zero (o : Option X.selectedAxis) (h : z ∈ Diagram.Grid.genuine (base ι (Set ι)))
    (l : Sheets.memberOf L z) (e : ∀ j ∈ X.flags, j ∈ L) :
    FreeAbelianGroup.map (keepAt o) (Source.unpack ι _ z) = 0 := by
  cases o with
  | none => exact Source.keep_zero h (Sheets.outside ι) l.1
  | some j => exact Source.keep_zero h (Sheets.inside j.val) (l.2 j.val (e _ j.property))

lemma unpack_observed (o : Option X.selectedAxis) {p q : Fin m → Sheets.Paint ι n}
    (g : pair (represented n) p q = Source.unpack ι _ z)
    (h : z ∈ Diagram.Grid.genuine (base ι (Set ι)))
    (l : Sheets.memberOf L z) (e : ∀ j ∈ X.flags, j ∈ L) :
    ∑ k, of (observationAt o (p k)) = ∑ k, of (observationAt o (q k)) := by
  have u := equal_sums (represented n) g (keepAt o) (kept_zero o h l e)
  obtain ⟨σ,hσ⟩ := Assembly.Pairing.permutation _ _ u
  rw [← Equiv.sum_comp σ (fun k => of (observationAt o (q k)))]
  exact Finset.sum_congr rfl (fun k _ => congrArg of (keepAt_eq o _ _ (hσ k)))

lemma unpack_balances {z : I → Sheets.Bundle ι} {L : I → List ι}
    {P Q : Fin m → I → Sheets.Paint ι n}
    (g : ∀ i, pair (represented n) (fun k => P k i) (fun k => Q k i) = Source.unpack ι _ (z i))
    (h : ∀ i, z i ∈ Diagram.Grid.genuine (base ι (Set ι)))
    (l : ∀ i, Sheets.memberOf (L i) (z i)) (e : ∀ i j, j ∈ X.flags → j ∈ L i) :
    X.balances P Q := fun i o => unpack_observed o (g i) (h i) (l i) (e i)

end HaefligerThurston.Fourier.Vertical.Stage
