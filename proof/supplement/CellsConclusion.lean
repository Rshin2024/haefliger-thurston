import CellsFive

/-! Consequences for low-dimensional test spaces. -/
noncomputable section
namespace HaefligerThurston.Cells
open scoped unitInterval Topology
open Metric

open Geometric Topology Set

variable {X : Type} [TopologicalSpace X] [T2Space X]

theorem relative_framed (h : SmoothConjecture) (n : ℕ) (hn : 0 < n)
    (D : Set X) [RelCWComplex (univ : Set X) D] (hd : Bound (univ : Set X) (2*n))
    (f g : C(X,Framed n)) (e : EqOn f g D) : f.HomotopicRel g D :=
  relative hd (h n hn) f g e

theorem cw_framed (h : SmoothConjecture) (n : ℕ) (hn : 0 < n)
    [CWComplex (univ : Set X)] (hd : Bound (univ : Set X) (2*n))
    (f : C(X,Framed n)) : f.Homotopic (ContinuousMap.const _ (basepoint n)) :=
  homotopic hd (h n hn) f _

end HaefligerThurston.Cells
