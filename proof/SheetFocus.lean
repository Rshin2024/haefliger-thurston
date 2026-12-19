import SheetInitial
import FourierLightResident

/-! The boundary is lifted to one active sheet with literal identity
on every other sheet. This is an actual simplicial map. -/
noncomputable section
namespace HaefligerThurston.Sheets
open Smooth Fourier Fourier.Graph Fourier.Graph.Color
open Refinement Refinement.Tuples Localize
open scoped Diagram Classical
variable {ι κ Λ X : Type} [Fintype ι] {n m j k r p t : ℕ}
    {A : ℕ → ℝ} {d : ℝ} {E : Set (Graph.Ω ι)}
    {F H : Palette ι κ (Fin (n+1))}
    {z : Cycle ι κ}
open Color.Source
variable {y : Bundle ι} {f h : Paint ι n}

variable {D : Gate ι p t} {V : Markers ι p} {l : List ι}

open Tower.Light
def isolated (ι G : Type) [Monoid G] : G →* (Set ι → G) where
  toFun g s := if s=∅ then g else 1
  map_one' := funext fun s => by simp
  map_mul' x y := by
    funext s
    change (if s=∅ then x*y else 1) =
      (if s=∅ then x else 1) * (if s=∅ then y else 1)
    split <;> simp

def embed (ι : Type) [Fintype ι] :
    Diagram.Morph (Graph.act ι) (Color.base ι (Set ι)) where
  points := isolated _ _
  maps := isolated _ _
  comm g := by
    funext s
    change (if s=∅ then Graph.act ι g else 1) = Graph.act ι (if s=∅ then g else 1)
    split <;> simp

def focus (ι : Type) [Fintype ι] := (embed ι).pass

lemma focus_origin (u : Graph.Chains ι) : origin ι (focus ι u) = u := by
  have e : (Diagram.each (Graph.act ι) (∅:Set ι)).comp (embed ι) = Diagram.Morph.self _ := by
    have a : (Diagram.each (Graph.act ι) (∅:Set ι)).points.comp (isolated ι (Actual ι)) =
        MonoidHom.id _ := by ext g; simp [Diagram.each,isolated]
    have b : (Diagram.each (Graph.act ι) (∅:Set ι)).maps.comp
        (isolated ι (Function.End (UnitAddTorus ι))) = MonoidHom.id _ := by
      apply MonoidHom.ext
      intro g
      simp [Diagram.each,isolated]
    simp only [Diagram.Morph.comp,embed,a,b]
    rfl
  rw [origin,focus,←Diagram.Morph.comp_pass,e,Diagram.Morph.self_pass]

def primaryPaint (f : Letter ι n) : Paint ι n :=
  combine (fun s => if s=∅ then f else Diagram.Family.point _ _ 1)

lemma focused (f : Letter ι n) :
    focus ι (Diagram.trace (actual f) (simplex (Graph.whole n))) = realize (primaryPaint f) := by
  have b : (embed ι).send (actual f) =
      (Diagram.Grid.inclusion (base ι (Set ι))).send (primaryPaint f) := by
    apply Diagram.Family.ext
    · funext x s
      dsimp [primaryPaint,combine,Diagram.Morph.send,embed,isolated,actual,Diagram.Grid.inclusion]
      split <;> rfl
    · funext t s
      change (if s=∅ then Graph.act ι (f.value t) else 1) =
        Graph.act ι ((primaryPaint f).value t s)
      dsimp [primaryPaint,combine]
      split <;> rfl
  rw [focus,Diagram.Morph.pass_trace,b];rfl

end HaefligerThurston.Sheets
