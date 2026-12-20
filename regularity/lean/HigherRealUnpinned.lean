import HigherRealRaisedAction

/-!
# Exactness of the unpinned rows in translated coordinates

No hypothesis on a Koszul filtration or on pinned homology remains.
The anchor coordinate is measured from its value on the right, so its
left action is pure negative differentiation in the anchor symbol.
-/

noncomputable section
namespace HaefligerThurston.Pinned
open Module MvPolynomial

variable {R J A : Type} [CommRing A] [Fintype R] [DecidableEq R] [Fintype J]
    (τ : Option J → Aˣ)

namespace Raised

def formula : Koszul.Formula (Positive.coordinates R (τ none)) (Marked R τ) :=
  CE.normalFormula _ (Positive.evalAt (τ none)) (Positive.value_eval (τ none))
    (fun x v => Marked.other τ x v) (fun j i v => Marked.E τ i j v)
    (apply_normal τ)

lemma reduce [Algebra ℚ A] (x : CE.Chains A (Positive R A) (Raised R τ))
    (hx : CE.boundary x = 0) :
    ∃ y z, x - CE.boundary y = CE.change (Positive.ofPinned (τ none))
      (CE.includeCoeff (A:=A) R) z :=
  CE.reduce_formula (Positive.coordinates R (τ none)) (Positive.ofPinned (τ none))
    (formula τ) CE.assemble_d (Positive.image (τ none)) x hx

end Raised

variable [Algebra ℚ A] [IsDomain A] [CharZero A] {i : ℕ}

theorem unpinned_exact (h : Fintype.card J + i < Fintype.card R) :
    CE.cycles A (Positive R A) (Raised R τ) i ≤ CE.boundaries A (Positive R A) (Raised R τ) i :=
  CE.via_reduction (Positive.ofPinned (τ none)) (CE.includeCoeff (A:=A) R)
    (Positive.retract (τ none)) (CE.projectCoeff R) (Positive.retract_pinned (τ none))
    CE.projectCoeff_include (Positive.bracket (τ none)) (Raised.compatible τ)
    (Raised.reduce τ) (pinned_exact τ h)

theorem unpinned_fill (h : Fintype.card J + i < Fintype.card R)
    (v : CE.Chains A (Positive R A) (Raised R τ))
    (hv : v ∈ CE.grade A (Positive R A) (Raised R τ) i) (hc : CE.boundary v = 0) :
    ∃ w ∈ CE.grade A (Positive R A) (Raised R τ) (i+1), CE.boundary w = v :=
  unpinned_exact τ h (show v ∈ CE.cycles A _ _ i from ⟨hv,hc⟩)

namespace Laurent

abbrev Unpinned (R J : Type) [Fintype J] := Positive R (Scalars R J)

abbrev RaisedHomology (R J : Type) [Fintype R] [DecidableEq R] [Fintype J] (i : ℕ) :=
  Relative (CE.cycles (Scalars R J) (Unpinned R J) (Raised R (tau R J)) i)
    (CE.boundaries (Scalars R J) (Unpinned R J) (Raised R (tau R J)) i)

theorem unpinned_vanishing (n m i : ℕ) (h : i+(m+1) ≤ n) :
    Subsingleton (RaisedHomology (Fin n) (Fin m) i) := by
  let _ := domain (Fin n) (Fin m)
  let _ := characteristic (Fin n) (Fin m)
  apply relative_zero
  exact unpinned_exact (R:=Fin n) (i:=i) (tau (Fin n) (Fin m)) (by simp;omega)

end Laurent
end HaefligerThurston.Pinned
