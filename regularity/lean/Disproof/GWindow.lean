import FiniteDirect.BoxCycle

/-!
# Recovering a compact transport from its fully marked rectangle

The chart inverse preserves the germ at every Euclidean point. Uniqueness
of global transport then gives the other composite of the two window maps.
-/
noncomputable section
namespace HTNegative.Reverse
open FiniteOrderTools Strip
open FiniteTransport FiniteTransport.Box

variable [FiniteDirect.Regularity]

theorem expanded_inward {n k : ℕ} {R : Region n} (win : Window R)
    (t : Simplex n k) : win.expanded (win.inward t) = t := by
  apply Subtype.ext
  apply Plaque.unique (win.expanded (win.inward t)).property t.property
  intro a x
  have charts := (Plaque.valid_local t.property).chartAt
  have hrep := rep_ofData R (Change.wrap win.f.inverse t.val)
    (win.back_valid t.property.support charts)
  have moved := Change.carry win.f (win.entire x) (hrep a _ (win.live x))
  exact ((win.through (win.inward t) a x).trans moved).trans
    (Change.round win.f.inverse (win.entire x) (charts a x))

theorem transports_acyclic {n N : ℕ} {R : Region n} (win : Window R)
    (h : Acyclic (obj R) N) : Acyclic (transports n) N :=
  h.retract win.back win.out (fun _ t => expanded_inward win t)

theorem transport_exact {n : ℕ} (l u : Fin n → ℝ) (hu : ∀ i, l i < u i)
    (h : Acyclic (obj (walls l u Finset.univ)) 2) :
    CategoryTheory.Limits.IsZero
      ((FiniteTransport.simplicial n).homology (ModuleCat.of ℤ ℤ) 2) :=
  ((transports n).acyclic_iff 2).mp
    (transports_acyclic (wallWindow l u hu) h) 2 (by decide) le_rfl

end HTNegative.Reverse
