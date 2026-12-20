import FullSlotPacketActual

/-!
# The signed vertical differential for arbitrary spectral compressions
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
  {a : Weight I} {W : Witness a} {C : Spectral.Compression W K}
  {s : I → ℝ} {A : ℕ → ℝ} {P Q : Fin m → I → Sheets.Paint ι n}
  {z : I → Sheets.Bundle ι}

def output (X : Stage ι I) (C : Spectral.Compression W K)
    (z : I → Sheets.Bundle ι) (i : I) := Slot.Develop.read X.anchor (C.map i) (z i)

def signed (u : ∀ k, Spectral.Reading C s A (P k)) (v : ∀ k, Spectral.Reading C s A (Q k)) :=
  FiniteSlot.signed (X.modelOf a) (fun k => H.entry (u k)) (fun k => H.entry (v k))

theorem uniform (u : ∀ k, Spectral.Reading C s A (P k)) (v : ∀ k, Spectral.Reading C s A (Q k)) :
    (X.splicing a).Uniform (X.full a).tests
      (fun k => H.entry (u k)) (fun k => H.entry (v k))
      (fun o i k l => Stage.observationAt o (P k i) = Stage.observationAt o (Q l i)) := by
  rintro S (_|j) k l e
  · exact H.read_compact (u k) (v l) S (fun i hi => Stage.observation_eq.mp (e i hi))
  exact H.read_sheet (u k) (v l) j S (fun i hi => Stage.observation_eq.mp (e i hi))

lemma output_eq (u : ∀ k, Spectral.Reading C s A (P k)) (v : ∀ k, Spectral.Reading C s A (Q k))
    (e : ∀ i, pair (Stage.represented n) (fun k => P k i) (fun k => Q k i) =
      Source.unpack ι _ (z i)) :
    output X C z = (X.full a).evaluate (_root_.HaefligerThurston.Vertical.project
      (X.modelOf a) (H.signed u v)) := by
  funext i
  rw [FiniteSlot.Splicing.signed_eval,output,Slot.Develop.read,
    AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,← e i,FiniteSlot.Occurrences.pair,map_sum]
  apply congrArg (_root_.HaefligerThurston.Vertical.project (Slot.Develop.localModel ι))
  change _ = ((X.full a).atSlot i).linear (H.signed u v)
  rw [signed,FiniteSlot.signed,map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [map_sub,map_sub,Placement.Linear.Model.Map.linear_gen,Placement.Linear.Model.Map.linear_gen]
  unfold Stage.represented
  rw [Slot.Develop.raw_of,Slot.Develop.raw_of,H.decoded (u k),H.decoded (v k)]
  rfl

include H in
omit [DecidableEq ι] [Nonempty ι] in
lemma output_face (u : ∀ k, Spectral.Reading C s A (P k)) (v : ∀ k, Spectral.Reading C s A (Q k))
    (e : ∀ i, pair (Stage.represented n) (fun k => P k i) (fun k => Q k i) =
      Source.unpack ι _ (z i))
    (g : ∀ i, z i ∈ Diagram.Grid.genuine (base ι (Set ι))) (i : I) :
    Slot.Develop.read X.anchor (C.map i) (Diagram.face (base ι (Set ι)) (z i)) =
      (Slot.Develop.localModel ι).d (output X C z i) := by
  have h : z i = Source.pack ι _ (pair (Stage.represented n) (fun k => P k i) (fun k => Q k i)) := by
    rw [e,Source.restored (g _)]
  rw [output,h,FiniteSlot.Occurrences.pair,map_sum,map_sum,map_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro k _
  simp only [map_sub,Stage.represented,Source.pack_of]
  exact congrArg₂ (· - ·) (Slot.Develop.read_face (H.eligible (u k) i) (simplex (Graph.whole n)))
    (Slot.Develop.read_face (H.eligible (v k) i) (simplex (Graph.whole n)))

end HaefligerThurston.Fourier.Vertical.View
