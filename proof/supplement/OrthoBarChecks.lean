import OrthoBarAll

/-! Checks for both presentations of the orthogonal bar and framed fiber. -/
open HaefligerThurston.Geometric
open HaefligerThurston.Geometric.OrthoBar

noncomputable example (n : ℕ) :
    ContinuousMap.HomotopyEquiv (BGL n)
      (bar ↥(Matrix.orthogonalGroup (Fin n) ℝ)).Space :=
  barEquivalence n

example (h : HaefligerThurston.SmoothConjecture) :
    ∀ n i : ℕ, i ≤ 2*n →
      Subsingleton (HomotopyGroup.Pi i (MatrixFiber n) (matrixPoint n)) :=
  matrix_iff.mpr h

#print axioms OrthoBar.Form.raw_unit
#print axioms OrthoBar.Form.Varies.factor
#print axioms OrthoBar.Form.isometry
#print axioms OrthoBar.metric_face
#print axioms OrthoBar.turn_end
#print axioms OrthoBar.turn_fixed
#print axioms OrthoBar.retraction
#print axioms OrthoBar.embedding
#print axioms OrthoBar.retractHomotopy
#print axioms OrthoBar.equivalence
#print axioms OrthoBar.leftHomotopy
#print axioms OrthoBar.rightHomotopy
#print axioms OrthoBar.fiberEquiv
#print axioms OrthoBar.homotopyEquiv
#print axioms OrthoBar.orthogonal_iff
#print axioms OrthoBar.matrixIso
#print axioms OrthoBar.matrixHomeo
#print axioms OrthoBar.barMatrix
#print axioms OrthoBar.barEquivalence
#print axioms OrthoBar.matrixFiberEquiv
#print axioms OrthoBar.matrices_retract
#print axioms OrthoBar.matrixRetraction
#print axioms OrthoBar.classifier_recovers
#print axioms OrthoBar.fullComparison
#print axioms OrthoBar.matrix_iff_plain
#print axioms OrthoBar.matrix_iff
