import FullSlotPacketOutput

/-!
# Reading uniformly bounded spectral packets in a refined vertical stage
-/

noncomputable section
namespace HaefligerThurston.Fourier.Vertical.View
open Filter Real Smooth AffinePlot
open scoped Classical Topology ContDiff RealInnerProductSpace Diagram
open ThinArray ThinArray.Slit Slot Slot.Boxes Assembly
open Graph Graph.Color Paths
open FiniteSlot.Occurrences
open Refinement.Tuples (Terms simplex)

variable {ι I : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {n m N b : ℕ}
  {X : Stage ι I} {K : I → Slot.Chart ι N b} (H : View X K)
  {a : Weight I} {W : Witness a} (C : Spectral.Compression W K)
  {s : I → ℝ} {A : ℕ → ℝ} {L : I → List ι} {z : I → Sheets.Bundle ι}

omit [DecidableEq ι] in
lemma realizes (h : Slot.Size W N A s ι)
    (t : ∀ i, Terms (Stage.admissible (K i) (s i) A n) m (Source.unpack ι _ (z i)))
    (g : ∀ i, z i ∈ Diagram.Grid.genuine (base ι (Set ι)))
    (l : ∀ i, Sheets.memberOf (L i) (z i)) :
    ∃ (P Q : Fin m → I → Sheets.Paint ι n),
      Nonempty (∀ k, Spectral.Reading C s A (P k)) ∧
      Nonempty (∀ k, Spectral.Reading C s A (Q k)) ∧
      ∀ i, pair (Stage.represented n) (fun k => P k i) (fun k => Q k i) =
        Source.unpack ι _ (z i) := by
  choose p q hp hq he using fun i => Stage.padded_list (h.nonneg i) h.nn (t i) (g i) (l i).1
  refine ⟨fun k i => p i k,fun k i => q i k,⟨?_⟩,⟨?_⟩,he⟩
  · exact fun k => Classical.choice (Spectral.reading C (fun i => hp i k) h)
  exact fun k => Classical.choice (Spectral.reading C (fun i => hq i k) h)

include H in
theorem result (h : Slot.Size W N A s ι)
    (t : ∀ i, Terms (Stage.admissible (K i) (s i) A n) m (Source.unpack ι _ (z i)))
    (g : ∀ i, z i ∈ Diagram.Grid.genuine (base ι (Set ι)))
    (l : ∀ i, Sheets.memberOf (L i) (z i)) (e : ∀ i j, j ∈ X.flags → j ∈ L i) :
    output X C z ∈ (X.signedSlots a).Q.chain n ∧
    (X.signedSlots a).Q.d (output X C z) =
      output X C (fun i => Diagram.face (base ι (Set ι)) (z i)) := by
  obtain ⟨P,Q,⟨u⟩,⟨v⟩,eq⟩ := realizes C h t g l
  have b := Stage.unpack_balances eq g l e
  constructor
  · rw [H.output_eq u v eq]
    exact FiniteSlot.Splicing.projected (X.respects_compact a) (X.respects_sheet a)
      _ _ (H.uniform u v) (Stage.matching b)
  exact funext (fun i => (H.output_face u v eq g i).symm)

include H in
theorem from_single (h : Slot.Size W N (faceCost A n) s ι) (he : ∀ i, Enough (s i) A)
    (t : ∀ i, Terms (Color.Single (Localize.protect (K i).label.walls
      (Localize.tolerance N b) (K i).step) (s i) A n) m (z i))
    (l : ∀ i, Sheets.memberOf (L i) (z i)) (e : ∀ i j, j ∈ X.flags → j ∈ L i) :
    output X C z ∈ (X.signedSlots a).Q.chain n ∧
    (X.signedSlots a).Q.d (output X C z) =
      output X C (fun i => Diagram.face (base ι (Set ι)) (z i)) := by
  apply H.result (m:=m*2^n) C h _ _ l e
  · intro i
    apply (Source.list (t i) (he i)).relax
    rintro _ ⟨p,hp,_,rfl⟩
    exact ⟨p,hp,rfl⟩
  intro i
  exact (t i).mem _ (fun _ e => Single.genuine e)

end HaefligerThurston.Fourier.Vertical.View
