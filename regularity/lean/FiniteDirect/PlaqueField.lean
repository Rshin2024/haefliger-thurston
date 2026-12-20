import FiniteDirect.Order
import FiniteDirect.PlaqueChartsData

/-! Germwise data of a transverse foliation. A separate local family may
be chosen at every point. Compatibility asks only for local agreement
of its germ with those specified at neighboring points. -/
noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteTransport.Plaque
open Filter
open scoped Topology ContDiff
variable {k n : ℕ} {T U : Data n k} {r : ℝ}

def Here (T U : Data n k) (a : Δ k) (x : E n) : Prop :=
  ∀ᶠ p : Δ k × Δ k × E n in 𝓝 (a,a,x),
    T p.1 p.2.1 p.2.2 = U p.1 p.2.1 p.2.2

def constant (n k : ℕ) : Data n k := fun _ _ x => x

structure Field (n k : ℕ) where
  maps : Δ k → E n → Data n k
  chart : ∀ a x, ChartAt (maps a x) a x
  agreement : ∀ (a : Δ k) (x : E n), ∀ᶠ p : Δ k × E n in 𝓝 (a,x),
    Here (maps a x) (maps p.1 p.2) p.1 p.2
  exterior : ∃ R : ℝ, ∀ (a : Δ k) (x : E n), R < ‖x‖ →
    Here (maps a x) (constant n k) a x

def Represents (d : Field n k) (T : Data n k) : Prop := ∀ a x, Here T (d.maps a x) a x

end FiniteTransport.Plaque
