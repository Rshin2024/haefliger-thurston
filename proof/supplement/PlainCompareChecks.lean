import PlainCompare
import GermSheets

/-!
# Checks on the independent statement

The quotient relation is exact and each original chart gives an open
sheet. The homeomorphisms in PlainCompareRealize preserve the
derivative and the basepoint before passing to homotopy.
-/
noncomputable section
namespace PlainHaefliger
open HaefligerThurston
open scoped Topology

theorem germ_eq {n : ℕ} (f g : Chart n) (x y : E n) (h : x ∈ f.val.source)
    (j : y ∈ g.val.source) :
    germ f x h = germ g y j ↔ x = y ∧ f.val =ᶠ[𝓝 x] g.val := by
  rw [← (arrowHomeo n).injective.eq_iff]
  exact Geometric.germ_eq (f:=chart f) (g:=chart g) (h:=h) (j:=j)

theorem sheet_open {n : ℕ} (f : Chart n) :
    Topology.IsOpenEmbedding (fun x : f.val.source => germ f x.val x.property) :=
  (arrowHomeo n).symm.isOpenEmbedding.comp (Geometric.sheet_open (chart f))

theorem linear_inverse {n k : ℕ} (A : LinearNerve n k) (i j : V k) :
    A.val i j * A.val j i = 1 ∧ A.val j i * A.val i j = 1 :=
  ⟨(asUnit A i j).val_inv,(asUnit A i j).inv_val⟩

example (h : HaefligerThurston.SmoothConjecture) :
    ∀ n i : ℕ, i ≤ 2*n →
    Subsingleton (HomotopyGroup.Pi i (Framed n) (basepoint n)) := answer h

end PlainHaefliger

#print axioms PlainHaefliger.germ_eq
#print axioms PlainHaefliger.sheet_open
#print axioms PlainHaefliger.linear_inverse
#print axioms PlainHaefliger.germLevel
#print axioms PlainHaefliger.linearLevel
#print axioms PlainHaefliger.derivative_square
#print axioms PlainHaefliger.normal_continuous
#print axioms PlainHaefliger.fiberHomeo
#print axioms PlainHaefliger.fiber_basepoint
#print axioms PlainHaefliger.homotopyEquiv
#print axioms PlainHaefliger.Zero.components
#print axioms PlainHaefliger.answer
#print axioms PlainHaefliger.question_iff
