import HigherRealMotion

/-!
# Vanishing for pinned polynomial currents

A is an arbitrary integral domain over the rationals. The marked coefficients are the
actual derivative-before-coordinate polynomial symbols with one marker
in each of the p direction columns. The theorem is stated directly on
the homogeneous CE cycles and boundaries. It assumes neither symbol
maps nor commutator, interpolation or homology hypotheses.
-/

noncomputable section
namespace HaefligerThurston.Pinned
open Module MvPolynomial HigherReal

variable {R J A : Type} [CommRing A] [Fintype J] [Fintype R] [DecidableEq R]
    [Algebra ℚ A] {i k : ℕ} (τ : Option J → Aˣ) (μ : DualLabels J ≃ Fin k)

namespace Symbols

omit [Algebra ℚ A] in
lemma ordered_diag (a b : R) (e : ℕ) (f : Fin i → K R (τ none : A)) (v : Marked R τ) :
    (∑ j, CE.ordered (moving (τ none)) (Marked.encode τ μ)
      (Function.update f j ⁅linear τ a b e,f j⁆) v) +
    CE.ordered (moving (τ none)) (Marked.encode τ μ) f ⁅linear τ a b e,v⁆ =
    diagonal τ μ a b e (CE.ordered (moving (τ none)) (Marked.encode τ μ) f v) := by
  simp only [ordered_eq]
  rw [diag_motion,instant_motion,Finset.sum_mul,Marked.act]

variable [IsDomain A] [CharZero A]

/-- The image identities hold on every homogeneous chain. -/
def laws (i : ℕ) : CE.Laws (fun d => μ (.inl d)) (parameters (i:=i) τ)
    (moving (R:=R) (J:=J) (k:=k) (τ none)) (Marked.encode τ μ) where
  decoder := Marked.unpack τ μ
  decode := Marked.recover τ μ
  Y := Marked.rightY τ
  D := Marked.rightD τ
  Ycomm := Marked.Y_comm τ
  Dcomm := Marked.D_comm τ
  Yenc a c _ hw :=
    CE.encode_change (moving (R:=R) (J:=J) (k:=k) (i:=i) (τ none)) (Marked.encode (R:=R) (i:=i) τ μ)
      (Marked.rightY τ a c) (rightY a c) (ordered_rightY μ τ a c) hw
  Denc a c _ hw :=
    CE.encode_change (moving (R:=R) (J:=J) (k:=k) (i:=i) (τ none)) (Marked.encode (R:=R) (i:=i) τ μ)
      (Marked.rightD τ a c) (rightD μ a c) (ordered_rightD μ τ a c) hw
  current := linear τ
  lie a b e _ hw :=
    (CE.encode_diag (moving (R:=R) (J:=J) (k:=k) (i:=i) (τ none)) (Marked.encode (R:=R) (i:=i) τ μ) (linear τ a b e)
      (diagonal τ μ a b e) (ordered_diag τ μ a b e) hw).trans
      (diag_ambient τ μ a b e _)

end Symbols

variable [IsDomain A] [CharZero A]

/-- Vanishing of the degree-i CE homology of the pinned current
algebra, evaluated at the designated units in the coefficient cells.
J is the set of the p−1 non-anchor cells. -/
theorem pinned_exact (h : Fintype.card J + i < Fintype.card R) :
    CE.cycles A (K R (τ none : A)) (Marked R τ) i ≤
      CE.boundaries A (K R (τ none : A)) (Marked R τ) i := by
  classical
  exact (Symbols.laws (R:=R) τ (Fintype.equivFin (DualLabels J)) i).exact h

theorem pinned_fill (h : Fintype.card J + i < Fintype.card R)
    (v : CE.Chains A (K R (τ none : A)) (Marked R τ))
    (hv : v ∈ CE.grade A (K R (τ none : A)) (Marked R τ) i)
    (hc : CE.boundary v = 0) :
    ∃ w ∈ CE.grade A (K R (τ none : A)) (Marked R τ) (i+1), CE.boundary w = v :=
  pinned_exact τ h (show v ∈ CE.cycles A _ _ i from ⟨hv,hc⟩)

end HaefligerThurston.Pinned
