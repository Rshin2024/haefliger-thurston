import Peak.WSInterface
import Peak.PInterface
import Peak.LInterface
import Peak.WRInterface
import Peak.AInput

/-! # The selected finite windows and their diagonal limits -/
noncomputable section
namespace Peak
open MeasureTheory Filter
open scoped Topology

variable {d : Shape}

structure WSeq (x : E d) (r δ β a L : ℝ) where
  N : ℕ → ℕ
  hN : Tendsto N atTop atTop
  npos : ∀ m, 0 < N m
  C : ℕ → ℝ
  hC : Tendsto C atTop atTop
  one : ∀ m, 1 ≤ C m
  η : ℕ → ℝ
  hη : Tendsto η atTop (𝓝 0)
  pos : ∀ m, 0 < η m
  J : ℕ → ℕ
  hJ : Tendsto J atTop atTop
  G : ∀ m, Grid d (N m)
  grid : ∀ m, GridOK x r δ β (η m) a L (G m)
  Ω : ℕ → Type
  fin : ∀ m, Fintype (Ω m)
  ne : ∀ m, Nonempty (Ω m)
  u : ∀ m, Fin (N m) → Ω m → Tone d
  law : ∀ m, @ToneLaw d (Ω m) (fin m) (N m) (C m) (η m) (u m)
  z : ∀ m, Cell d (N m) → Tone d
  valid : ∀ m q, Valid (N m) (z m q)
  pick : ∀ m, letI := fin m
    ∀ (p : ProbeCfg (G m) (C m) (J m)) (k : ObsKind d),
      |obs p k (z m) - avg (fun y => obs p k (sample (Function.uncurry (u m)) y))| ≤ η m
  f : Fin d.p → Maps d
  fits : ∀ m, Fits x r δ (fun i => f i m)
  ctrl_f : ∀ m i, ctrl L (f i m)
  approx : ∀ m i y, ‖form (f i m) y - (G m).tensor (z m) i 1 y‖ ≤ η m

attribute [instance] WSeq.fin WSeq.ne

namespace WSeq

variable {x : E d} {r δ β a L : ℝ}

lemma data (S : WSeq x r δ β a L) (m : ℕ) : GridData x r β a L (S.G m) :=
  (S.grid m).toGridData

def cost (d : Shape) (a : ℝ) := 20*(d.p:ℝ)/a + 2

end WSeq
end Peak
