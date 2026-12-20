import Disproof.MSplice

/-! Independence of a family of compact bar cycles indexed by Cantor space. -/
noncomputable section
namespace HTNegative.Many
open M

abbrev Branch := ℕ → Bool

def Fills (z : Two) (k : ℕ) (w : Fin k → ℤ) (C : ℕ) : Prop :=
  ∃ a b d : Fin k → D,
    (∀ j, ctrl C (a j) ∧ ctrl C (b j) ∧ ctrl C (d j)) ∧
    z = ∑ j, w j • bd (a j) (b j) (d j)

def Independent (F G : Branch → D) : Prop :=
  ∀ (l : ℕ) (t : Fin l → Branch), Function.Injective t →
    ∀ (z : Fin l → ℤ) (i : Fin l), z i ≠ 0 →
    ∀ (k : ℕ) (w : Fin k → ℤ) (C : ℕ),
      ¬ Fills (∑ j, z j • torus (F (t j)) (G (t j))) k w C

def IndependentFamily : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ F G : Branch → D,
    (∀ b, Critical.Small 2 1 δ (F b) ∧ Critical.Small 2 1 δ (G b) ∧
      ∀ x, F b x = x ∨ G b x = x) ∧ Independent F G

abbrev ArrayTwo := (Maps × Maps) →₀ ℤ

def arrEdge (a b : Maps) : ArrayTwo := Finsupp.single (a,b) 1

def arrTorus (a b : Maps) : ArrayTwo := arrEdge a b - arrEdge b a

def arrBd (a b d : Maps) : ArrayTwo :=
  arrEdge b d - arrEdge (a*b) d + arrEdge a (b*d) - arrEdge a b

def ArrFills (z : ArrayTwo) (k : ℕ) (w : Fin k → ℤ) : Prop :=
  ∃ a b d : Fin k → Maps,
    (∀ j, uniformD (a j) ∧ uniformD (b j) ∧ uniformD (d j)) ∧
    z = ∑ j, w j • arrBd (a j) (b j) (d j)

def Quiet (a : Code) (N : ℕ) (c : ℕ → Code) : Prop :=
  ∀ n j, j < N+n+1 → c n j = before a N j

end HTNegative.Many
