import FiniteDirect.Order
import FiniteDirect.BoxWalls
import FiniteDirect.FoldEnd
import FiniteDirect.BoxLogistic
import FiniteDirect.BoxCompact

/-!
# Integral spatial-cube acyclicity

Changing spatial coordinates identifies a fully marked rectangle
with the compact-support calculation. Fragmentation and slicing
then remove marked coordinate pairs one at a time.
-/
noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteTransport.Box
open Plaque Filter
open scoped Topology ContDiff

variable {n k m j : ℕ} {R S : Region n} {T U W : Data n k}

open FiniteOrderTools Strip CategoryTheory.Limits


def wallWindow (l u : Fin n → ℝ) (h : ∀ i, l i < u i) :
    Window (walls l u Finset.univ) where
  f := Logistic.chart l u h
  compact := brick_compact l u
  entire _ := Set.mem_univ _
  interior x := by
    change (∀ i, l i < x i ∧ x i < u i) ↔ _
    constructor
    · intro hx
      refine ⟨fun i => ⟨(hx i).1.le,(hx i).2.le⟩,?_⟩
      rintro ⟨_,i,_,hi|hi⟩
      · exact (hx i).1.ne hi.symm
      · exact (hx i).2.ne hi
    · rintro ⟨hw,hb⟩ i
      have h₀ : x i ≠ l i := fun e => hb ⟨hw,i,Finset.mem_univ _,.inl e⟩
      have h₁ : x i ≠ u i := fun e => hb ⟨hw,i,Finset.mem_univ _,.inr e⟩
      exact ⟨lt_of_le_of_ne (hw i).1 h₀.symm,lt_of_le_of_ne (hw i).2 h₁⟩

theorem last (n : ℕ)
    (h : IsZero ((FiniteTransport.simplicial n).homology (ModuleCat.of ℤ ℤ) 1)) : Last n :=
  fun l u hu => (wallWindow l u hu).acyclic h

theorem free (D : Slab n) : D.FreeEnds :=
  fun {_ _} h L H e N => D.end_acyclic h L H e N

/-- Each free coordinate adds one degree to the given degree-one result. -/
theorem cube (n : ℕ)
    (h : IsZero ((FiniteTransport.simplicial n).homology (ModuleCat.of ℤ ℤ) 1)) :
    Acyclic (obj (unitRegion n)) (n+1) :=
  unit_fill (last n h) free

#print axioms last
#print axioms free
#print axioms cube

end FiniteTransport.Box
