import Pair.WObs

/-! Finite scalar observations of a marked orbit. Each derivative and
Jacobian is evaluated at an independently selected translated point. -/
noncomputable section
namespace HTPair
variable {d : Shape} {n J : ℕ}

abbrev OldFeatures (d : Shape) (J : ℕ) :=
  (Fin J → ℝ) × (Fin J × Fin J → Matrix d) ×
    (Fin J × Fin J → ℝ) × (Fin J × Fin J → ℝ)

def oldFeatures (G : Grid d n) (F : Fin J → D d) (k : ℕ) (x : E d) : OldFeatures d J :=
  (fun i => G.total (F i x),
   fun ij => fderiv ℝ (F ij.1 : E d → E d) (F ij.2 x),
   fun ij => jac (F ij.1) (F ij.2 x),
   fun ij => near n k (F ij.1 x) (F ij.2 x))

abbrev Features (d : Shape) (J : ℕ) := Freq d × OldFeatures d J

def features (G : Grid d n) (F : Fin J → D d) (k : ℕ) (x : E d) (q : Freq d) :
    Features d J := (q, oldFeatures G F k x)

def Form (G : Grid d n) (C : ℝ) (J : ℕ) (W : Mask d) : Prop :=
  ∃ (F : Fin J → D d) (H : Features d J → ℝ),
    (∀ i, ctrl C (F i)) ∧ (∀ z, |H z| ≤ C) ∧
    (∀ z z', |H z - H z'| ≤ C * dist z z') ∧
    ∀ k x q, W k x q = H (features G F k x q)

end HTPair
