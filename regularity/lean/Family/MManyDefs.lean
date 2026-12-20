import Family.MDefs

/-! Independence of a family of compact bar cycles indexed by Cantor space. -/
noncomputable section
namespace HTFamily.Many
open M

abbrev Branch := ℕ → Bool

variable {d : ℕ}

def Fills (z : Two d) (k : ℕ) (w : Fin k → ℤ) (C : ℕ) : Prop :=
  ∃ a b c : Fin k → D d,
    (∀ j, ctrl C (a j) ∧ ctrl C (b j) ∧ ctrl C (c j)) ∧
    z = ∑ j, w j • bd (a j) (b j) (c j)

def Independent (F G : Branch → D d) : Prop :=
  ∀ (l : ℕ) (t : Fin l → Branch), Function.Injective t →
    ∀ (z : Fin l → ℤ) (i : Fin l), z i ≠ 0 →
    ∀ (k : ℕ) (w : Fin k → ℤ) (C : ℕ),
      ¬ Fills (∑ j, z j • torus (F (t j)) (G (t j))) k w C

def IndependentFamily (d : ℕ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ F G : Branch → D d,
    (∀ b, Critical.Small (d+1) 1 δ (F b) ∧ Critical.Small (d+1) 1 δ (G b) ∧
      ∀ x, F b x = x ∨ G b x = x) ∧ Independent F G

abbrev ArrayTwo (d : ℕ) := (Maps d × Maps d) →₀ ℤ

def arrEdge (a b : Maps d) : ArrayTwo d := Finsupp.single (a,b) 1

def arrTorus (a b : Maps d) : ArrayTwo d := arrEdge a b - arrEdge b a

def arrBd (a b c : Maps d) : ArrayTwo d :=
  arrEdge b c - arrEdge (a*b) c + arrEdge a (b*c) - arrEdge a b

def ArrFills (z : ArrayTwo d) (k : ℕ) (w : Fin k → ℤ) : Prop :=
  ∃ a b c : Fin k → Maps d,
    (∀ j, uniformD (a j) ∧ uniformD (b j) ∧ uniformD (c j)) ∧
    z = ∑ j, w j • arrBd (a j) (b j) (c j)

end HTFamily.Many

