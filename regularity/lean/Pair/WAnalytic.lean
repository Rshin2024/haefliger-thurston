import Pair.WGridInterface
import Pair.WObs
import Pair.PForm
import Pair.Profile

/-! # Scalar estimates against profiles uniformly approximable by finite templates -/
noncomputable section
namespace HTPair
open MeasureTheory Filter
open scoped Topology
variable {d : Shape}

structure Approximable (N : ℕ → ℕ) (G : ∀ m, Grid d (N m)) (W : ℕ → Mask d) : Prop where
  cont : ∀ m k, k < N m → Continuous (Function.uncurry (W m k))
  bound : ∃ B : ℝ, 1 ≤ B ∧ ∀ m k, k < N m → ∀ x q, |W m k x q| ≤ B
  approx : ∀ R ε : ℝ, 0 < R → 0 < ε →
    ∃ C : ℝ, ∃ J : ℕ, ∃ V : ℕ → Mask d, 1 ≤ C ∧ (∀ m, Form (G m) C J (V m)) ∧
      ∀ m k, k < N m → ∀ x, ‖x‖ ≤ R → ∀ q, |W m k x q - V m k x q| ≤ ε

def Grid.target {n : ℕ} (G : Grid d n) (i j : Fin d.p) (g h : D d)
    (W V : Mask d) : ℝ :=
  if i = j then G.amp^2 / (2*(d.p:ℝ)) * avg (fun k : Fin n =>
    ∫ x, (G.total (g x))^2 * near n k.val (g x) (h x) *
      (∫ q, W k.val x q * V k.val x q ∂law d))
  else 0

def errScalar (U : Weight d) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop, ∀ y, |U m y| ≤ ε

structure WAnalytic (x : E d) (r β a L : ℝ) where
  N : ℕ → ℕ
  hN : Tendsto N atTop atTop
  npos : ∀ m, 0 < N m
  G : ∀ m, Grid d (N m)
  data : ∀ m, GridData x r β a L (G m)
  mass : ∀ m, β ≤ ∫ y, max 0 (2*(G m).total y-1) * (G m).total y ^ 2
  z : ∀ m, Cell d (N m) → Tone d
  valid : ∀ m q, Valid (N m) (z m q)
  f : Fin d.p → Maps d
  unif : ∀ i, uniformD (f i)
  approx : ∀ i (l : Ind d), errScalar (fun m y => form (f i m) y l -
    (G m).read (z m) i 1 (fun _ _ q => power (unit d q) l) y)
  regular : ∀ i (g : Maps d) (W : ℕ → Mask d), uniformD g → Approximable N G W →
    signal (fun m => (G m).read (z m) i (g m) (W m))
  weak : ∀ i (g : Maps d) (W : ℕ → Mask d) (w : Weight d), uniformD g →
    Approximable N G W → lip w →
      Tendsto (fun m => (G m).weak (z m) i (g m) (W m) (w m)) atTop (𝓝 0)
  gram : ∀ i j (g h : Maps d) (W V : ℕ → Mask d), uniformD g → uniformD h →
    Approximable N G W → Approximable N G V →
    Tendsto (fun m => (G m).gram (z m) i j (g m) (h m) (W m) (V m) -
      (G m).target i j (g m) (h m) (W m) (V m)) atTop (𝓝 0)

end HTPair

