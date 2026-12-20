import Orbit.WGridInterface
import Orbit.WObs
import Orbit.PForm
import Orbit.Profile

/-! # Scalar estimates against profiles uniformly approximable by finite templates -/
noncomputable section
namespace HTOrbit
open MeasureTheory Filter
open scoped Topology
variable {d : Shape}

structure Approximable (N : ℕ → ℕ) (G : ∀ m, Grid d (N m)) (W : ℕ → Weight d) : Prop where
  cont : ∀ m k, k < N m → Continuous (W m k)
  bound : ∃ B : ℝ, 1 ≤ B ∧ ∀ m k, k < N m → ∀ x, |W m k x| ≤ B
  approx : ∀ R ε : ℝ, 0 < R → 0 < ε →
    ∃ C : ℝ, ∃ J : ℕ, ∃ V : ℕ → Weight d, 1 ≤ C ∧ (∀ m, Form (G m) C J (V m)) ∧
      ∀ m k, k < N m → ∀ x, ‖x‖ ≤ R → |W m k x - V m k x| ≤ ε

def Grid.target {n : ℕ} (G : Grid d n) (i j : Fin d.p) (g h : D d)
    (W V : Weight d) : ℝ :=
  if i = j then G.amp^2 / (2*(d.p:ℝ)) * avg (fun k : Fin n =>
    ∫ x, (G.total (g x))^2 * near n k.val (g x) (h x) * W k.val x * V k.val x)
  else 0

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
  approx : ∀ i, err (forms (f i) -
    (fun m y => (G m).read (z m) i 1 1 y • axis i))
  regular : ∀ i (g : Maps d) (W : ℕ → Weight d), uniformD g → Approximable N G W →
    signal (fun m => (G m).read (z m) i (g m) (W m))
  weak : ∀ i (g : Maps d) (W : ℕ → Weight d) (w : Weight d), uniformD g →
    Approximable N G W → lip w →
      Tendsto (fun m => (G m).weak (z m) i (g m) (W m) (w m)) atTop (𝓝 0)
  gram : ∀ i j (g h : Maps d) (W V : ℕ → Weight d), uniformD g → uniformD h →
    Approximable N G W → Approximable N G V →
    Tendsto (fun m => (G m).gram (z m) i j (g m) (h m) (W m) (V m) -
      (G m).target i j (g m) (h m) (W m) (V m)) atTop (𝓝 0)

end HTOrbit
