import Orbit.MBar

/-! # Finite integral relations among higher commuting tori -/
noncomputable section
namespace HTOrbit.M

abbrev Branch := ℕ → Bool
variable {d : Shape}

def Fills (z : Bar (D d) d.p) (k : ℕ) (w : Fin k → ℤ) (C : ℕ) : Prop :=
  ∃ a : Fin k → Fin (d.p + 1) → D d,
    (∀ j i, ctrl C (a j i)) ∧ z = ∑ j, w j • bd (a j)

def Independent (F : Branch → Fin d.p → D d) : Prop :=
  ∀ (l : ℕ) (t : Fin l → Branch), Function.Injective t →
    ∀ (z : Fin l → ℤ) (i : Fin l), z i ≠ 0 →
    ∀ (k : ℕ) (w : Fin k → ℤ) (C : ℕ),
      ¬ Fills (d:=d) (∑ j, z j • torus (F (t j))) k w C

def IndependentFamily (d : Shape) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ F : Branch → Fin d.p → D d,
    (∀ b i, Critical.Small (d.d+1) 1 δ (F b i)) ∧
    (∀ b i j, i ≠ j → ∀ x, F b i x = x ∨ F b j x = x) ∧ Independent F

def ArrFills (z : Bar (Maps d) d.p) (k : ℕ) (w : Fin k → ℤ) : Prop :=
  ∃ a : Fin k → Fin (d.p+1) → Maps d,
    (∀ j i, uniformD (a j i)) ∧ z = ∑ j, w j • bd (a j)

end HTOrbit.M
