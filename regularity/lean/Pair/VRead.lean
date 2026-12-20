import Pair.VInterface

/-! # Scalar readings of a polynomial column on the terminal fiber -/
noncomputable section
namespace HTPair.V
open HTOrbit.V MeasureTheory
open scoped ENNReal Classical

variable {G J Y Z : Type} [Group G] [Countable G]
    [MeasurableSpace Y] [MeasurableSpace Z] {ν : Measure Y} {σ : Measure Z}
    {s : Space G} {K : J → s.X → G → ℝ} {E : J → Set s.X}
    (f : Fiber s ν σ) (h : Rows s K) (b : Trunc s K Set.univ E)

def rowNorm (y : Y) (j : J) (u : G) (z : Z) : ℝ :=
  let x := f.point (y,z)
  ‖h.row j x (s.rep x u)‖

def reading (y : Y) (m : ℕ) (j : J) (u : G) (z : Z) : ℝ :=
  let x := f.point (y,z)
  inner ℝ (h.row j x (s.rep x u)) (b.vec m x)

def lowReading (y : Y) (m : ℕ) (j : J) (u : G) (z : Z) : ℝ :=
  if s.T u (f.point (y,z)) ∈ E j then 0 else reading f h b y m j u z

def eval (y : Y) (m : ℕ) (j : J) (u : G) (z : Z) : ℝ :=
  f.weight u y z * reading f h b y m j u z

def diag (y : Y) (m : ℕ) (z : Z) : ℝ :=
  let x := f.point (y,z)
  b.vec m x (s.o x)

def total (y : Y) (D : Set Z) (m : ℕ) (j : J) (u : G) : ℝ :=
  ∫ z in D, eval f h b y m j u z ∂σ

def lowTotal (y : Y) (D : Set Z) (m : ℕ) (j : J) (u : G) : ℝ :=
  ∫ z in D, f.weight u y z * lowReading f h b y m j u z ∂σ

def RowBound (y : Y) (D : Set Z) : Prop :=
  ∀ j u, ∃ c : ℝ, ∀ z ∈ D, |rowNorm f h y j u z| ≤ c

end HTPair.V
