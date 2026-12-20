import FullSlotOutput

/-!
# Bounded genuine arrays enter normalized simultaneous chains and commute with boundary
-/

noncomputable section
namespace HaefligerThurston.Fourier.Vertical.Stage
open Filter Real Smooth AffinePlot
open scoped Classical Topology ContDiff RealInnerProductSpace Diagram
open ThinArray ThinArray.Slit Slot Slot.Boxes Assembly
open Graph Graph.Color
open FiniteSlot.Occurrences
open Refinement.Tuples (Terms)
open FreeAbelianGroup

variable {ι I : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {n m b : ℕ}
  {X : Stage ι I} {a : Weight I} {W : Witness a} {K : I → Slot.Chart ι X.N b}
  {d : I → ℝ} {A : ℕ → ℝ} {L : I → List ι} {z : I → Sheets.Bundle ι}

omit [DecidableEq ι] in
theorem realizes (h : Slot.Size W X.N A d ι)
    (t : ∀ i, Terms (admissible (K i) (d i) A n) m (Source.unpack ι _ (z i)))
    (g : ∀ i, z i ∈ Diagram.Grid.genuine (base ι (Set ι)))
    (l : ∀ i, Sheets.memberOf (L i) (z i)) :
    ∃ (P Q : Fin m → I → Sheets.Paint ι n),
      Nonempty (∀ k, Reading W d A K (P k)) ∧ Nonempty (∀ k, Reading W d A K (Q k)) ∧
      ∀ i, pair (represented n) (fun k => P k i) (fun k => Q k i) = Source.unpack ι _ (z i) := by
  choose p q hp hq he using fun i => padded_list (h.nonneg i) h.nn (t i) (g i) (l i).1
  refine ⟨fun k i => p i k,fun k i => q i k,⟨?_⟩,⟨?_⟩,he⟩
  · exact fun k => Classical.choice (Slot.reading (fun i => hp i k) h)
  exact fun k => Classical.choice (Slot.reading (fun i => hq i k) h)

include K in
theorem output_result (H : Boxes.Uniform X.tag K)
    (hv : ∀ i, (K i).axis.vector ∈ X.axes i)
    (h : Slot.Size W X.N A d ι)
    (t : ∀ i, Terms (admissible (K i) (d i) A n) m (Source.unpack ι _ (z i)))
    (g : ∀ i, z i ∈ Diagram.Grid.genuine (base ι (Set ι)))
    (l : ∀ i, Sheets.memberOf (L i) (z i)) (e : ∀ i j, j ∈ X.flags → j ∈ L i) :
    X.output K W z ∈ (X.signedSlots a).Q.chain n ∧
    (X.signedSlots a).Q.d (X.output K W z) =
      X.output K W (fun i => Diagram.face (base ι (Set ι)) (z i)) := by
  obtain ⟨P,Q,⟨u⟩,⟨v⟩,eq⟩ := realizes h t g l
  constructor
  · rw [output_eq H u v eq]
    exact simultaneous_normalized H u v hv (unpack_balances eq g l e)
  exact funext (fun i => (output_face H u v eq g i).symm)

theorem from_single (H : Boxes.Uniform X.tag K)
    (hv : ∀ i, (K i).axis.vector ∈ X.axes i)
    (h : Slot.Size W X.N (faceCost A n) d ι) (he : ∀ i, Enough (d i) A)
    (t : ∀ i, Terms (Color.Single (Localize.protect (K i).label.walls
      (Localize.tolerance X.N b) (K i).step) (d i) A n) m (z i))
    (l : ∀ i, Sheets.memberOf (L i) (z i)) (e : ∀ i j, j ∈ X.flags → j ∈ L i) :
    X.output K W z ∈ (X.signedSlots a).Q.chain n ∧
    (X.signedSlots a).Q.d (X.output K W z) =
      X.output K W (fun i => Diagram.face (base ι (Set ι)) (z i)) := by
  apply output_result (m:=m*2^n) H hv h _ _ l e
  · intro i
    apply (Source.list (t i) (he i)).relax
    rintro _ ⟨p,hp,_,rfl⟩
    exact ⟨p,hp,rfl⟩
  intro i
  exact (t i).mem _ (fun _ e => Single.genuine e)

end HaefligerThurston.Fourier.Vertical.Stage
