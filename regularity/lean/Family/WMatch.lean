import Family.WBounds
import Family.WRInterface

noncomputable section
namespace HTFamily
open Equiv Metric MeasureTheory Filter
open scoped Topology ContDiff

variable {d : ℕ}

structure Chosen (x : E d) (r δ β a L e : ℝ) (N : ℕ → ℕ)
    (G : ∀ m, Grid d (N m)) (z : ∀ m, Cell d (N m) → Tone d) (f g : Maps d) : Prop where
  large : Tendsto N atTop atTop
  gd : ∀ m, GridData x r β a L (G m)
  val : ∀ m i, Valid (N m) (z m i)
  small : ∀ m, FitPair x r δ (f m) (g m)
  cf : uniformD f
  cg : uniformD g
  nonzero : ∀ m, e ≤ ∫ y, ((G m).wave (z m) 0 y)^2
  errL : err ((fun m => form (f m)) - batchT N G z 0 1)
  errR : err ((fun m => form (g m)) - batchT N G z 1 1)
  tests : ∀ (m : ℕ) (p : ProbeCfg d ((m:ℝ)+1)) (k : ObsKind d), k ≠ .mass →
    |obs p k (G m) (z m)| ≤ ((m:ℝ)+1)⁻¹

def Matches (d : ℕ) : Prop :=
  ∀ (x : E d) (r δ : ℝ), 0 < r → 0 < δ →
    ∃ (β a L e : ℝ) (N : ℕ → ℕ) (G : ∀ m, Grid d (N m))
      (z : ∀ m, Cell d (N m) → Tone d) (f g : Maps d),
      0 < β ∧ 0 < a ∧ 1 ≤ L ∧ 0 < e ∧ Chosen x r δ β a L e N G z f g

end HTFamily

