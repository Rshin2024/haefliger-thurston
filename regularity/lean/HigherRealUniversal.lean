import HigherRealTranslation

/-!
# The original rational positive-current row in right-coordinate symbols

In the first factor the coordinate acting on the right is s. In the
remaining factors y is measured relative to s. Consequently an ordinary
letter f(x,t) acts in the translated formulas as f(x+s,t), including
the first factor. The exterior algebra is now over the rationals.
-/

noncomputable section
namespace HaefligerThurston.Pinned.Universal
open Module MvPolynomial Laurent
open scoped TensorProduct

variable (R J : Type) [Fintype R] [DecidableEq R] [Fintype J]

abbrev Coefficients := Raised R (tau R J)

def location (a : R) : Scalars R J :=
  algebraMap (PolynomialRing R J) (Scalars R J) (X (.inl a))

def letter := Positive.letter (location R J)

instance : LieRingModule (Positive R ℚ) (Coefficients R J) where
  bracket x v := ⁅letter R J x,v⁆
  add_lie x y v := by
    change ⁅letter R J (x+y),v⁆ = _
    rw [map_add,add_lie]
  lie_add x v w := lie_add (letter R J x) v w
  leibniz_lie x y v := by
    change ⁅letter R J x,⁅letter R J y,v⁆⁆ =
      ⁅letter R J ⁅x,y⁆,v⁆ + ⁅letter R J y,⁅letter R J x,v⁆⁆
    rw [letter,Positive.letter_bracket,leibniz_lie]

instance : LieModule ℚ (Positive R ℚ) (Coefficients R J) where
  smul_lie a x v := by
    change ⁅letter R J (a • x),v⁆ = a • ⁅letter R J x,v⁆
    rw [map_smul,←IsScalarTower.algebraMap_smul (Scalars R J) a (letter R J x),
      smul_lie,IsScalarTower.algebraMap_smul]
  lie_smul a x v := by
    change ⁅letter R J x,a • v⁆ = a • ⁅letter R J x,v⁆
    rw [←IsScalarTower.algebraMap_smul (Scalars R J) a v,lie_smul,
      IsScalarTower.algebraMap_smul]

abbrev Chains := CE.Chains ℚ (Positive R ℚ) (Coefficients R J)
abbrev Grade (i : ℕ) := CE.grade ℚ (Positive R ℚ) (Coefficients R J) i
abbrev Cycles (i : ℕ) := CE.cycles ℚ (Positive R ℚ) (Coefficients R J) i
abbrev Boundaries (i : ℕ) := CE.boundaries ℚ (Positive R ℚ) (Coefficients R J) i
abbrev Homology (i : ℕ) := Laurent.Relative (Cycles R J i) (Boundaries R J i)

variable {R J} {i : ℕ}

theorem exact (h : Fintype.card J + i < Fintype.card R) :
    Cycles R J i ≤ Boundaries R J i := by
  let _ := domain R J
  let _ := characteristic R J
  exact CE.Extension.descend (V:=Coefficients R J) (letter R J) (Positive.split (location R J))
    (Positive.split_letter _) (Positive.span _) (Positive.letter_bracket _) (fun _ _ => rfl) i
    (unpinned_exact (tau R J) h)

theorem fill (h : Fintype.card J + i < Fintype.card R)
    (v : Chains R J) (hv : v ∈ Grade R J i) (hc : CE.boundary v = 0) :
    ∃ w ∈ Grade R J (i+1), CE.boundary w = v :=
  exact h (show v ∈ Cycles R J i from ⟨hv,hc⟩)

theorem vanish (h : Fintype.card J + i < Fintype.card R) :
    Subsingleton (Homology R J i) := relative_zero (exact h)

theorem universal_vanishing (n m i : ℕ) (h : i+(m+1) ≤ n) :
    Subsingleton (Homology (Fin n) (Fin m) i) := vanish (by simp;omega)

end HaefligerThurston.Pinned.Universal
