import FiniteDirect.Order
import FiniteDirect.TransportStatement
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-! A family of *local* transport maps. Only germs where the two
endpoints coincide matter. The spatial support is bounded uniformly.
There is no path-independence assumption between distant endpoints. -/
noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteTransport.Plaque
open Filter
open scoped Topology ContDiff
variable {k n : ℕ} {T U : Data n k} {r : ℝ}

def Supported (T : Data n k) : Prop :=
  ∃ R : ℝ, ∀ a b x, R < ‖x‖ → T a b x = x

def Regular (T : Data n k) (a b : Δ k) (x : E n) : Prop :=
  ∃ V ∈ 𝓝 (a.val,b.val,x), ∃ G : Parameters k × Parameters k × E n → E n,
    ContDiffOn ℝ FiniteDirect.order G V ∧
    ∀ (s t : Δ k) y, (s.val,t.val,y) ∈ V → G (s.val,t.val,y) = T s t y

def Flat (T : Data n k) (a b c : Δ k) (x : E n) : Prop :=
  T b c (T a b x) = T a c x

structure Local (T : Data n k) : Prop where
  identity : ∀ a x, T a a x = x
  support : Supported T
  smooth : ∀ a x, Regular T a a x
  law : ∀ (a : Δ k) (x : E n), ∀ᶠ p : Δ k × Δ k × Δ k × E n in 𝓝 (a,a,a,x),
    Flat T p.1 p.2.1 p.2.2.1 p.2.2.2

def Agree (T U : Data n k) : Prop :=
  ∀ (a : Δ k) (x : E n), ∀ᶠ p : Δ k × Δ k × E n in 𝓝 (a,a,x),
    T p.1 p.2.1 p.2.2 = U p.1 p.2.1 p.2.2

def Triangle (T : Data n k) (r : ℝ) : Prop :=
  ∀ a b c, dist a b < r → dist b c < r → dist a c < r → ∀ x, Flat T a b c x

def Spatial (T : Data n k) (r : ℝ) : Prop :=
  ∀ a b, dist a b < r → ContDiff ℝ FiniteDirect.order (T a b)

def Near (T U : Data n k) (r : ℝ) : Prop :=
  ∀ a b, dist a b < r → T a b = U a b

end FiniteTransport.Plaque
