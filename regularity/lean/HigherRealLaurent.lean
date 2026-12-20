import HigherRealPinned
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-!
# The actual rational Laurent coefficient ring

The variables in R are the anchor coordinates. The variables in
Option J are the p current parameters, with none the anchored one.
Inverting their product inverts exactly the required parameters.
-/

noncomputable section
namespace HaefligerThurston.Pinned.Laurent
open Module MvPolynomial

abbrev PolynomialRing (R J : Type) := MvPolynomial (R ⊕ Option J) ℚ

def denominator (R J : Type) [Fintype J] : PolynomialRing R J :=
  ∏ c : Option J, X (.inr c)

abbrev Scalars (R J : Type) [Fintype J] := Localization.Away (denominator R J)

variable (R J : Type) [Fintype J]

lemma domain : IsDomain (Scalars R J) :=
  Localization.Away.isDomain (Finset.prod_ne_zero_iff.mpr fun _ _ => X_ne_zero _)

lemma characteristic : CharZero (Scalars R J) := by
  let _ := domain R J
  constructor
  intro a b h
  have he : (a:ℚ) = b := (algebraMap ℚ (Scalars R J)).injective (by simpa using h)
  exact_mod_cast he

lemma tau_unit (c : Option J) :
    IsUnit (algebraMap (PolynomialRing R J) (Scalars R J) (X (.inr c))) := by
  apply IsLocalization.Away.isUnit_of_dvd (denominator R J)
  exact Finset.dvd_prod_of_mem (fun d : Option J => (X (.inr d) : PolynomialRing R J))
    (Finset.mem_univ c)

def tau (c : Option J) : (Scalars R J)ˣ := (tau_unit R J c).unit

lemma tau_value (c : Option J) :
    (tau R J c : Scalars R J) = algebraMap (PolynomialRing R J) (Scalars R J) (X (.inr c)) :=
  (tau_unit R J c).unit_spec

variable [Fintype R] [DecidableEq R]

abbrev Fields := K R (tau R J none : Scalars R J)
abbrev Coefficients := Marked R (tau R J)
abbrev Chains := CE.Chains (Scalars R J) (Fields R J) (Coefficients R J)
abbrev Grade (i : ℕ) := CE.grade (Scalars R J) (Fields R J) (Coefficients R J) i
abbrev Cycles (i : ℕ) := CE.cycles (Scalars R J) (Fields R J) (Coefficients R J) i
abbrev Boundaries (i : ℕ) := CE.boundaries (Scalars R J) (Fields R J) (Coefficients R J) i

abbrev Relative {A M : Type} [CommRing A] [AddCommGroup M] [Module A M]
    (Z B : Submodule A M) := Z ⧸ B.comap Z.subtype

lemma relative_zero {A M : Type} [CommRing A] [AddCommGroup M] [Module A M]
    {Z B : Submodule A M} (h : Z ≤ B) : Subsingleton (Relative Z B) := by
  apply Subsingleton.intro
  intro x y
  induction x using Submodule.Quotient.induction_on with
  | _ x =>
    induction y using Submodule.Quotient.induction_on with
    | _ y =>
      apply (Submodule.Quotient.eq _).mpr
      exact h ((x-y : Z).property)

/-- Homology as the quotient of actual cycles by actual boundaries. -/
abbrev Homology (i : ℕ) :=
  Relative (Cycles R J i) (Boundaries R J i)

variable {R J} {i : ℕ}

theorem exact (h : Fintype.card J + i < Fintype.card R) :
    Cycles R J i ≤ Boundaries R J i := by
  let _ := domain R J
  let _ := characteristic R J
  exact pinned_exact (tau R J) h

theorem fill (h : Fintype.card J + i < Fintype.card R)
    (v : Chains R J) (hv : v ∈ Grade R J i) (hc : CE.boundary v = 0) :
    ∃ w ∈ Grade R J (i+1), CE.boundary w = v :=
  exact h (show v ∈ Cycles R J i from ⟨hv,hc⟩)

theorem vanish (h : Fintype.card J + i < Fintype.card R) :
    Subsingleton (Homology R J i) := relative_zero (exact h)

/-- n rows, p=m+1 Weyl factors, and i+p ≤ n. -/
theorem pinned_vanishing (n m i : ℕ) (h : i + (m+1) ≤ n) :
    Subsingleton (Homology (Fin n) (Fin m) i) :=
  vanish (by simp;omega)

end HaefligerThurston.Pinned.Laurent
