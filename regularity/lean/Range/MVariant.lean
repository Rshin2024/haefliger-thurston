import Range.MVariantData
import Range.MModel

/-! Coordinatewise vertical operators on the augmented Čech nerve. -/
noncomputable section
namespace HTRange
open FiniteTransport FiniteOrderTools.Placement.Linear

variable {n r a j k m : ℕ} {M : Marks} {U : Set (E n)}

def NObj.pull (x : NObj n r M U a k) (u : Fin (j+1) → Fin (k+1)) : NObj n r M U a j where
  tip := x.tip.pull u
  row i := (x.row i).pull u
  over i := congrArg (fun z : ZObj n r M U k => z.pull u) (x.over i)

theorem NObj.pull_base (u : Fin (j+1) → Fin (k+1)) :
    (nBase n r M U a k).pull u = nBase n r M U a j :=
  NObj.ext (ZObj.pull_base u) (fun _ => YObj.pull_base u)

theorem NObj.pull_id (x : NObj n r M U a k) : x.pull id = x :=
  NObj.ext x.tip.pull_id (fun i => (x.row i).pull_id)

theorem NObj.pull_comp (x : NObj n r M U a k)
    (u : Fin (j+1) → Fin (k+1)) (v : Fin (m+1) → Fin (j+1)) :
    (x.pull u).pull v = x.pull (u ∘ v) :=
  NObj.ext (x.tip.pull_comp u v) (fun i => (x.row i).pull_comp u v)

def N (n r : ℕ) (M : Marks) (U : Set (E n)) (a : ℕ) : Model where
  obj := NObj n r M U a
  base := nBase n r M U a
  vertex := NObj.vertex
  pull := NObj.pull
  identity := NObj.pull_id
  base_pull := NObj.pull_base
  comp := NObj.pull_comp

end HTRange
