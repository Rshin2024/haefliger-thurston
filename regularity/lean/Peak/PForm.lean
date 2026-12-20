import Peak.PFeatures
import Peak.WBase

/-! A finite mask template uses one bounded Lipschitz function. -/
namespace Peak

def Form {d : Shape} {n : ℕ} (G : Grid d n) (C : ℝ) (J : ℕ) (W : Weight d) : Prop :=
  ∃ (F : Fin J → D d) (H : Features J → ℝ),
    (∀ j, ctrl C (F j)) ∧ (∀ z, |H z| ≤ C) ∧
    (∀ z z', |H z - H z'| ≤ C * dist z z') ∧
    ∀ k y, W k y = H (fun j => jac (F j) y,
      fun p => min 8 (band n k / ((n:ℝ)+1) * dist (F p.1 y) (F p.2 y)), G.total y)

end Peak
