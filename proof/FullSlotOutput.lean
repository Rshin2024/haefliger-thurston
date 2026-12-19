import FullSlotDevelopChain

/-!
# The canonical compressed array and its boundary on each slot
-/

noncomputable section
namespace HaefligerThurston.Fourier.Vertical.Stage
open Filter Real Smooth AffinePlot
open scoped Classical Topology ContDiff RealInnerProductSpace Diagram
open ThinArray ThinArray.Slit Slot Slot.Boxes Assembly
open Graph Graph.Color
open FiniteSlot.Occurrences
open Refinement.Tuples (simplex)
open FreeAbelianGroup

variable {ι I : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {n m b : ℕ}
  {X : Stage ι I} {a : Weight I} {W : Witness a} {K : I → Slot.Chart ι X.N b}
  {d : I → ℝ} {A : ℕ → ℝ} {P Q : Fin m → I → Sheets.Paint ι n}
  (H : Boxes.Uniform X.tag K) {z : I → Sheets.Bundle ι}

def develop (X : Stage ι I) {b : ℕ} (K : I → Slot.Chart ι X.N b) (W : Witness a) (i : I) :=
  Develop.read X.anchor (zoom K W i)

def output (X : Stage ι I) {b : ℕ} (K : I → Slot.Chart ι X.N b) (W : Witness a)
    (z : I → Sheets.Bundle ι) := fun i => X.develop K W i (z i)

lemma output_eq (u : ∀ k, Reading W d A K (P k)) (v : ∀ k, Reading W d A K (Q k))
    (e : ∀ i, pair (represented n) (fun k => P k i) (fun k => Q k i) = Source.unpack ι _ (z i)) :
    X.output K W z = (X.full a).evaluate (_root_.HaefligerThurston.Vertical.project
      (X.modelOf a) (signedReading H u v)) := by
  funext i
  rw [FiniteSlot.Splicing.signed_eval,output,develop,Develop.read,
    AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,← e i,FiniteSlot.Occurrences.pair,map_sum]
  apply congrArg (_root_.HaefligerThurston.Vertical.project (Develop.localModel ι))
  change _ = ((X.full a).atSlot i).linear (signedReading H u v)
  rw [signedReading,FiniteSlot.signed,map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [map_sub,map_sub,Placement.Linear.Model.Map.linear_gen,Placement.Linear.Model.Map.linear_gen]
  unfold represented
  rw [Develop.raw_of,Develop.raw_of]
  change _ = Placement.Linear.Model.gen (M:=Develop.localModel ι) ((u k).array.plot i) -
    Placement.Linear.Model.gen (M:=Develop.localModel ι) ((v k).array.plot i)
  rw [← Develop.reading (u k),← Develop.reading (v k),H.start]
  rfl

omit [DecidableEq ι] [Nonempty ι] in
include H in
lemma output_face (u : ∀ k, Reading W d A K (P k)) (v : ∀ k, Reading W d A K (Q k))
    (e : ∀ i, pair (represented n) (fun k => P k i) (fun k => Q k i) = Source.unpack ι _ (z i))
    (g : ∀ i, z i ∈ Diagram.Grid.genuine (base ι (Set ι))) (i : I) :
    X.develop K W i (Diagram.face (base ι (Set ι)) (z i)) =
      (Develop.localModel ι).d (X.output K W z i) := by
  have h : z i = Source.pack ι _ (pair (represented n) (fun k => P k i) (fun k => Q k i)) := by
    rw [e,Source.restored (g _)]
  rw [output,develop,h,FiniteSlot.Occurrences.pair,map_sum,map_sum,map_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro k _
  have hx := Develop.eligible (u k) i
  have hy := Develop.eligible (v k) i
  rw [H.start] at hx hy
  simp only [map_sub,represented,Source.pack_of]
  exact congrArg₂ (· - ·) (Develop.read_face hx (simplex (Graph.whole n)))
    (Develop.read_face hy (simplex (Graph.whole n)))

end HaefligerThurston.Fourier.Vertical.Stage
