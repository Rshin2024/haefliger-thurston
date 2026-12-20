import Peak.WGridInterface

/-! Deterministic tests and the transport identity for a single slow mask. -/
noncomputable section
namespace Peak
open Filter MeasureTheory
open scoped Topology

variable {d : Shape}

def batchP (N : ℕ → ℕ) (G : ∀ m, Grid d (N m))
    (z : ∀ m, Cell d (N m) → Tone d) (W : ℕ → Weight d)
    (i : Fin d.p) (b : Maps d) : Probe d :=
  fun m => (G m).probe (z m) i (b m) (W m)

structure ProbeLaw (U : Fin d.p → Maps d → Probe d) : Prop where
  regular : ∀ i b, uniformD b → good (U i b)
  weak : ∀ i b w l, uniformD b → lip w →
    Tendsto (fun m => ∫ x, w m x * U i b m x l) atTop (𝓝 0)
  rule : ∀ i g a, uniformD g → uniformD a →
    Tendsto (fun m => observe (g*a) (U i 1) 1 m - observe a (U i 1) 1 m -
      observe g (U i a⁻¹) 1 m) atTop (𝓝 0)

def ProbeRule (d : Shape) : Prop :=
  ∀ {N : ℕ → ℕ} {G : ∀ m, Grid d (N m)} {z : ∀ m, Cell d (N m) → Tone d}
    {W : ℕ → Weight d} {x : E d} {r β a L : ℝ},
    1 ≤ L → Tendsto N atTop atTop → (∀ m, GridData x r β a L (G m)) →
    (∀ m t, Valid (N m) (z m t)) → Slow N W → ProbeLaw (batchP N G z W)

end Peak
