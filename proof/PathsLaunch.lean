import SheetControl

/-!
# Data after the height correction on sheet coefficients

The underlying diagram and its actor estimates are shared with
the cut construction. The partial sums have an exact finite list
cost and all projection tests are on actual normalized chains.
-/

noncomputable section
namespace HaefligerThurston.Paths
open Fourier Fourier.Graph Refinement Refinement.Tuples
open scoped Diagram Classical

variable {ι : Type} [Fintype ι] {p t : ℕ} {D : Localize.Gate ι p t}
  {R : DiagramFilling (Sheets.W ι) p}

structure Launch (C : Localize.Control D R) (J : R.Index → List ι)
    (k b : ℕ) (f : ℕ → ℕ) : Prop where
  root : J R.root = []
  restrict : ∀ i j, j ∈ (R.X.row i).support → J j ⊆ J i
  terms : ∀ m, Terms (Cut.entry R.h (fun i d z =>
      (C.label i).active ∧ R.h i < p ∧
      Color.Saved D k (R.stage i) (C.label i).walls d z) (p+1)) (f m) (R.pieces m)
  marked : ∀ m i, Sheets.memberOf (J i) (R.pieces m i)
  original : Terms (Color.Saved D k 0 (C.label R.root).walls p) b R.value
  initial : Sheets.memberOf [] R.value
  stages : ∃ c : ℕ, ∀ m i, i ∈ (R.pieces m).support → R.stage i ≤ m+c

end HaefligerThurston.Paths
