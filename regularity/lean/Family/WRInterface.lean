import Family.WGridInterface

noncomputable section
namespace HTFamily
open Filter
open scoped Topology

def batchT {d : ℕ} (N : ℕ → ℕ) (G : ∀ m, Grid d (N m))
    (z : ∀ m, Cell d (N m) → Tone d) (i : Fin 2) (g : Maps d) : Probe d :=
  fun m => (G m).tensor (z m) i (g m)

def WaveRule (d : ℕ) : Prop :=
  ∀ {N : ℕ → ℕ} {G : ∀ m, Grid d (N m)} {z : ∀ m, Cell d (N m) → Tone d}
    {x : E d} {r β a L : ℝ}, 0 < r → 0 < β → 0 < a → 1 ≤ L →
    Tendsto N atTop atTop → (∀ m, GridData x r β a L (G m)) →
    (∀ m j, Valid (N m) (z m j)) →
    (∀ i g, uniformD g → good (batchT N G z i g)) →
    (∀ i g w l, uniformD g → lip w →
      Tendsto (fun m => ∫ y, w m y * batchT N G z i g m y l) atTop (𝓝 0)) →
    ∀ i b w g h, uniformD b → lip w → uniformD g → uniformD h →
      Tendsto (fun m => observe (g*h) (batchT N G z i b) w m -
        observe h (batchT N G z i b) w m -
        observe g (batchT N G z i (b*h⁻¹)) (shift h w) m) atTop (𝓝 0)

end HTFamily

